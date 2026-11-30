import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup27

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d16279 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b19 : v 19 := u5x3 (d15697 v h) (neg2 b70) (neg2 b72) (neg2 b69) b6
  have b14 : v 14 := u5x3 h.g11.c1154 b6 (neg2 b69) (neg2 b70) (neg2 b72)
  have b75 : v 75 := u5x3 h.g11.c1148 b6 (neg2 b69) (neg2 b70) (neg2 b72)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b18 : ¬ v 18 := u4x0 h.g4.c372 (neg2 b19) (neg2 b26) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b34 : ¬ v 34 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  exact u8x8 (d16269 v h) b57 b39 b23 b114 (neg2 b70) (neg2 b69) (neg2 b3) (neg2 b225)

theorem d16280 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 163 ∨ ¬ v 12 ∨ v 75 ∨ v 160 ∨ v 118 ∨ v 119 ∨ v 73 ∨ ¬ v 2 ∨ ¬ v 72 ∨ v 159 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b42 : v 42 := u9x1 (d15728 v h) (neg2 b163) b121 b162 b119 b160 b159 b118 b6
  have b43 : ¬ v 43 := u4x3 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b42)
  exact u8x8 (d15721 v h) b76 (neg2 b42) b75 (neg2 b87) b43 b5 b73 (neg2 b2)

theorem d16281 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 19 ∨ v 34 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b72 : v 72 := u7x0 (d16278 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b70 : ¬ v 70 := u7x0 (d16279 v h) (neg2 b72) (neg2 b69) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b75 : ¬ v 75 := u11x0 (d15700 v h) b124 b196 b160 b126 b162 b234 b198 (neg2 b69) b19 b6
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b73 : ¬ v 73 := u3x2 (d15000 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b76 : v 76 := u14x0 (d16280 v h) (neg2 b163) (neg2 b12) b75 b160 b118 b119 b73 (neg2 b2) (neg2 b72) b159 (neg2 b27) (neg2 b26) b6
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b21 : v 21 := u5x1 h.g12.c1410 b18 b70 b71 (neg2 b76)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b230 : v 230 := u5x4 h.g40.c5236 b10 b37 b158 (neg2 b208)
  have b61 : v 61 := u5x4 h.g40.c5238 b10 b37 b158 (neg2 b208)
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b57 : ¬ v 57 := u4x2 h.g5.c480 (neg2 b17) (neg2 b21) (neg2 b61)
  have b226 : v 226 := u5x1 h.g31.c3954 (neg2 b230) b227 b228 b229
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  exact u2x2 h.g31.c3922 (neg2 b226) b93

theorem d16282 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 34 ∨ v 18 ∨ v 70 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b24 : v 24 := u5x4 h.g12.c1411 b18 b21 b70 b71
  have b40 : v 40 := u5x4 h.g16.c1899 b34 b37 b70 b71
  exact u4x4 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33) (neg2 b40)

theorem d16283 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33)
  exact u3x3 (d8738 v h) b35 b5 (neg2 b19)

theorem d16284 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : v 72 := u7x0 (d16278 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b70 : ¬ v 70 := u7x0 (d16279 v h) (neg2 b72) (neg2 b69) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x0 (d16283 v h) b5 (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b10 : ¬ v 10 := u7x0 (d16282 v h) b34 b18 b70 b71 (neg2 b3) (neg2 b225)
  have b266 : ¬ v 266 := u10x0 (d16281 v h) b19 b34 b18 (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d16285 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b72 : v 72 := u7x0 (d16278 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b70 : ¬ v 70 := u7x0 (d16279 v h) (neg2 b72) (neg2 b69) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x0 (d16283 v h) b5 (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b75 : ¬ v 75 := u11x0 (d15700 v h) b124 b196 b160 b126 b162 b234 b198 (neg2 b69) b19 b6
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b73 : ¬ v 73 := u3x2 (d15000 v h) b18 (neg2 b74)
  have b34 : v 34 := u8x0 (d16284 v h) b18 (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b84 : ¬ v 84 := u5x4 h.g16.c1943 b35 b73 b38 b75
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b267 : ¬ v 267 := u16x0 (d15727 v h) b71 b75 b157 b198 b196 (neg2 b74) b73 (neg2 b2) b195 b18 (neg2 b26) (neg2 b27) b154 (neg2 b3) (neg2 b225)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d16286 (v : Nat → Prop) (h : Inputs v) : v 267 ∨ v 114 ∨ ¬ v 35 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : ¬ v 267 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b72 : v 72 := u7x0 (d16278 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b70 : ¬ v 70 := u7x0 (d16279 v h) (neg2 b72) (neg2 b69) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b18 : v 18 := u7x0 (d16285 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b89 : ¬ v 89 := u4x0 (d16142 v h) (neg2 b101) (neg2 b18) (neg2 b17)
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x0 (d16283 v h) b5 (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b75 : ¬ v 75 := u11x0 (d15700 v h) b124 b196 b160 b126 b162 b234 b198 (neg2 b69) b19 b6
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b29 : v 29 := u7x0 (d16277 v h) (neg2 b208) b267 (neg2 b18) b265 (neg2 b26) (neg2 b225)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b40 : v 40 := u5x4 h.g16.c1899 b34 b37 b70 b71
  have b84 : ¬ v 84 := u5x4 h.g16.c1898 b34 b37 b70 b71
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g6.c522 (neg2 b27) (neg2 b35) (neg2 b40)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b253 : ¬ v 253 := u3x0 h.g33.c4098 (neg2 b69) b16
  have b181 : ¬ v 181 := u3x0 h.g27.c3634 (neg2 b69) b16
  have b148 : ¬ v 148 := u3x1 h.g45.c6437 (neg2 b261) b16
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b20 : v 20 := u9x7 (d15032 v h) (neg2 b74) b253 b217 b181 b148 b32 b24 b77
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41)
  exact u5x5 h.g18.c2350 b44 b77 b46 b79 b48

theorem d16287 (v : Nat → Prop) (h : Inputs v) : v 114 ∨ ¬ v 35 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : ¬ v 114 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u7x0 (d16285 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b72 : v 72 := u7x0 (d16278 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b70 : ¬ v 70 := u7x0 (d16279 v h) (neg2 b72) (neg2 b69) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b267 : v 267 := u9x0 (d16286 v h) b114 (neg2 b35) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b10 : v 10 := u4x1 (d15559 v h) (neg2 b267) b5 (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b40 : v 40 := u5x4 h.g16.c1899 b34 b37 b70 b71
  have b84 : ¬ v 84 := u5x4 h.g16.c1898 b34 b37 b70 b71
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b371 : ¬ v 371 := u2x0 h.g54.c7340 b220
  have b370 : ¬ v 370 := u2x0 h.g54.c7332 b184
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b8 : ¬ v 8 := u6x2 (d15481 v h) b80 b79 b25 (neg2 b3) (neg2 b225)
  have b20 : v 20 := u5x0 h.g13.c1499 b21 (neg2 b74) b79 b80
  exact u8x8 (d15472 v h) b80 (neg2 b20) b79 (neg2 b69) b8 b25 (neg2 b3) (neg2 b225)

theorem d16288 (v : Nat → Prop) (h : Inputs v) : v 267 ∨ ¬ v 35 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : ¬ v 267 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b72 : v 72 := u7x0 (d16278 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b70 : ¬ v 70 := u7x0 (d16279 v h) (neg2 b72) (neg2 b69) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b114 : v 114 := u8x0 (d16287 v h) (neg2 b35) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u7x0 (d16285 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b89 : ¬ v 89 := u4x0 (d16142 v h) (neg2 b101) (neg2 b18) (neg2 b17)
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b29 : v 29 := u7x0 (d16277 v h) (neg2 b208) b267 (neg2 b18) b265 (neg2 b26) (neg2 b225)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b40 : v 40 := u5x4 h.g16.c1899 b34 b37 b70 b71
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g6.c522 (neg2 b27) (neg2 b35) (neg2 b40)
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b253 : ¬ v 253 := u3x0 h.g33.c4098 (neg2 b69) b16
  have b148 : ¬ v 148 := u3x1 h.g45.c6437 (neg2 b261) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d16289 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u7x0 (d16285 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b72 : v 72 := u7x0 (d16278 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b70 : ¬ v 70 := u7x0 (d16279 v h) (neg2 b72) (neg2 b69) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x0 (d16283 v h) b5 (neg2 b225)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b114 : v 114 := u8x0 (d16287 v h) (neg2 b35) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b155 : ¬ v 155 := u3x0 h.g25.c3471 (neg2 b82) b34
  have b267 : v 267 := u8x0 (d16288 v h) (neg2 b35) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b43 : v 43 := u8x5 (d15523 v h) (neg2 b267) b157 b154 b155 b196 b198 b195
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b41 : ¬ v 41 := u4x2 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b43)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  exact u4x4 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d16290 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 119 ∨ v 35 ∨ v 118 ∨ v 121 ∨ v 160 ∨ v 162 ∨ v 159 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b83 : ¬ v 83 := u3x1 h.g26.c3512 (neg2 b161) b35
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  exact u2x2 h.g23.c3242 (neg2 b120) b83

theorem d16291 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b72 : v 72 := u7x0 (d16278 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b70 : ¬ v 70 := u7x0 (d16279 v h) (neg2 b72) (neg2 b69) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b19 : ¬ v 19 := u3x0 (d16283 v h) b5 (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b18 : v 18 := u7x0 (d16285 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b35 : ¬ v 35 := u7x0 (d16289 v h) (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b163 : ¬ v 163 := u9x0 (d16290 v h) b119 b35 b118 b121 b160 b162 b159 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b10 : v 10 := u4x1 (d15559 v h) (neg2 b267) b5 (neg2 b225)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b84 : ¬ v 84 := u5x4 h.g16.c1898 b34 b37 b70 b71
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d16292 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 34 ∨ v 18 ∨ v 69 ∨ v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  exact u4x4 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33) (neg2 b38)

theorem d16293 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 19 ∨ v 126 ∨ v 162 ∨ v 234 ∨ v 198 ∨ v 160 ∨ v 196 ∨ v 124 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : ¬ v 75 := u13x0 (d15706 v h) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123
  exact u2x2 h.g22.c3143 (neg2 b107) b75

theorem d16294 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 126 ∨ v 162 ∨ v 234 ∨ v 198 ∨ v 34 ∨ v 160 ∨ v 196 ∨ v 124 ∨ v 106 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  have b41 : ¬ v 41 := u4x2 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b204 : v 204 := u4x0 (d8039 v h) b25 (neg2 b225) b41
  have b44 : v 44 := u9x0 (d14880 v h) (neg2 b204) b378 b322 b350 b376 b348 b320 b85
  have b7 : v 7 := u3x2 h.g46.c6549 (neg2 b275) (neg2 b204)
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d16295 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 72 ∨ ¬ v 70 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b19 : ¬ v 19 := u3x0 (d16283 v h) b5 (neg2 b225)
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d16296 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 208 ∨ ¬ v 72 ∨ ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b75 : v 75 := u5x3 h.g11.c1175 b6 b10 (neg2 b70) (neg2 b72)
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  exact u4x4 h.g29.c3813 (neg2 b208) b205 b206 b207

theorem d16297 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 37 ∨ v 155 ∨ ¬ v 158 ∨ v 154 ∨ v 35 ∨ ¬ v 72 ∨ v 74 ∨ v 18 ∨ ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b14 : v 14 := u5x3 h.g11.c1181 b6 b10 (neg2 b70) (neg2 b72)
  have b75 : v 75 := u5x3 h.g11.c1175 b6 b10 (neg2 b70) (neg2 b72)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  exact u5x5 h.g16.c1984 b35 b37 b74 b39 b76

theorem d16298 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b69 : ¬ v 69 := u6x0 (d16291 v h) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b72 : v 72 := u6x0 (d16292 v h) b34 b18 b69 b71 (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b35 : ¬ v 35 := u13x0 (d16294 v h) b126 b162 b234 b198 b34 b160 b196 b124 b106 (neg2 b27) (neg2 b26) (neg2 b225)
  have b5 : v 5 := u4x0 (d16295 v h) (neg2 b72) (neg2 b70) (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b68 : ¬ v 68 := u6x0 (d12579 v h) b34 b1 b155 b2 b114
  have b37 : ¬ v 37 := u6x0 (d16296 v h) (neg2 b208) (neg2 b72) (neg2 b70) (neg2 b3) (neg2 b225)
  have b10 : v 10 := u12x0 (d16297 v h) b37 b155 (neg2 b158) b154 b35 (neg2 b72) b74 b18 (neg2 b70) (neg2 b3) (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b61 : v 61 := u5x4 h.g40.c5319 b21 b37 b163 (neg2 b208)
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b29 : ¬ v 29 := u4x1 h.g7.c598 (neg2 b26) (neg2 b58) (neg2 b61)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b67 : v 67 := u5x3 h.g13.c1572 b25 b29 b66 b68
  exact u3x3 h.g25.c3475 (neg2 b156) (neg2 b67) b2

theorem d16299 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 35 ∨ ¬ v 34 ∨ v 74 ∨ v 18 ∨ ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b2 : v 2 := u4x0 (d15569 v h) b18 b5 (neg2 b225)
  have b19 : ¬ v 19 := u3x0 (d16283 v h) b5 (neg2 b225)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b73 : v 73 := u7x6 (d14814 v h) b76 b6 b35 (neg2 b3) b74 (neg2 b33)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b37 : v 37 := u5x1 h.g16.c1984 b35 b74 b39 b76
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  exact u3x3 h.g45.c6473 (neg2 b266) (neg2 b158) b18

theorem d16300 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 5 ∨ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b43 : v 43 := u8x2 (d15730 v h) (neg2 b5) b71 b72 b69 (neg2 b26) (neg2 b27) (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  exact u7x7 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b72 b69

theorem d16301 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : ¬ v 69 := u6x0 (d16291 v h) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b34 : v 34 := u7x0 (d16298 v h) b18 (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b5 : v 5 := u8x0 (d16299 v h) b35 (neg2 b34) b74 b18 (neg2 b70) (neg2 b3) (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b72 : v 72 := u7x0 (d16300 v h) (neg2 b5) b69 (neg2 b27) (neg2 b26) b71 (neg2 b225)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b37 : ¬ v 37 := u6x0 (d16296 v h) (neg2 b208) (neg2 b72) (neg2 b70) (neg2 b3) (neg2 b225)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b40 : v 40 := u5x4 h.g16.c1980 b35 b37 b74 b75
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b61 : v 61 := u5x4 h.g40.c5319 b21 b37 b163 (neg2 b208)
  have b235 : v 235 := u5x4 h.g40.c5317 b21 b37 b163 (neg2 b208)
  have b32 : ¬ v 32 := u4x1 h.g6.c517 (neg2 b26) (neg2 b34) (neg2 b40)
  have b233 : v 233 := u4x2 (d12728 v h) (neg2 b235) b231 b234
  have b29 : v 29 := u5x1 h.g13.c1574 b25 b66 b67 b32
  have b95 : v 95 := u2x1 h.g31.c3971 (neg2 b233)
  have b58 : ¬ v 58 := u4x2 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b61)
  exact u3x3 h.g25.c3481 (neg2 b156) (neg2 b95) b58

theorem d16302 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 72 ∨ v 71 ∨ v 69 ∨ ¬ v 33 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u8x5 (d10914 v h) b69 b72 b71 (neg2 b17) (neg2 b18) (neg2 b38) (neg2 b33)
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d16303 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 18 ∨ v 69 ∨ v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  exact u7x7 (d16302 v h) (neg2 b38) b72 b71 b69 (neg2 b33) (neg2 b17) (neg2 b18)

theorem d16304 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b69 : ¬ v 69 := u6x0 (d16291 v h) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b18 : v 18 := u6x0 (d16301 v h) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b72 : v 72 := u5x0 (d16303 v h) (neg2 b18) b69 b71 (neg2 b225)
  have b5 : v 5 := u4x0 (d16295 v h) (neg2 b72) (neg2 b70) (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b68 : ¬ v 68 := u6x0 (d12579 v h) b34 b1 b155 b2 b114
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b21 : ¬ v 21 := u4x1 h.g4.c374 (neg2 b18) (neg2 b26) (neg2 b29)
  have b37 : ¬ v 37 := u6x0 (d16296 v h) (neg2 b208) (neg2 b72) (neg2 b70) (neg2 b3) (neg2 b225)
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  exact u5x5 h.g40.c5319 b21 b37 b163 (neg2 b208) b61

theorem d16305 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 34 ∨ v 18 ∨ ¬ v 69 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b80 : v 80 := u6x0 (d16268 v h) b79 (neg2 b70) (neg2 b69) (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b19 : v 19 := u13x11 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b123
  have b35 : v 35 := u5x3 (d15613 v h) (neg2 b115) b25 b27 b105
  exact u4x4 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d16306 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 70 ∨ v 34 ∨ v 18 ∨ v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : v 21 := u5x1 h.g12.c1409 b18 b70 b71 b72
  have b37 : v 37 := u5x1 h.g16.c1897 b34 b70 b71 b72
  exact u4x4 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33) (neg2 b37)

theorem d16307 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 18 ∨ ¬ v 69 ∨ v 27 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b70 : ¬ v 70 := u7x0 (d16305 v h) b34 b18 (neg2 b69) b27 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b10 : ¬ v 10 := u7x0 (d16282 v h) b34 b18 b70 b71 (neg2 b3) (neg2 b225)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b111 : v 111 := u5x1 (d15330 v h) (neg2 b101) b109 b18 b27
  have b72 : v 72 := u6x0 (d16306 v h) b70 b34 b18 b71 (neg2 b225)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b171 : ¬ v 171 := u3x0 h.g27.c3575 (neg2 b72) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b35 : ¬ v 35 := u4x3 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b133 : ¬ v 133 := u2x0 h.g24.c3325 b82
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b37 : v 37 := u5x1 h.g16.c1898 b34 b70 b71 (neg2 b84)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b76 : ¬ v 76 := u5x4 h.g12.c1410 b18 b21 b70 b71
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b7 : v 7 := u7x3 (d15293 v h) b265 b10 b21 b18 b27 b276
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b29 : v 29 := u10x8 (d16237 v h) (neg2 b79) b135 b207 b243 b171 b205 b241 b169 b133
  have b20 : ¬ v 20 := u4x3 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19)
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  exact u5x5 h.g16.c1942 b35 b73 b38 b75 b76

theorem d16308 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 69 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : v 78 := u8x4 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b79 (neg2 b33) (neg2 b3)
  have b80 : v 80 := u6x0 (d16268 v h) b79 (neg2 b70) (neg2 b69) (neg2 b3) (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b19 : v 19 := u13x11 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b123
  have b35 : v 35 := u5x3 (d15613 v h) (neg2 b115) b25 b27 b105
  exact u4x4 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d16309 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 37 ∨ v 10 ∨ ¬ v 79 ∨ ¬ v 74 ∨ v 73 ∨ ¬ v 34 ∨ ¬ v 2 ∨ v 123 ∨ v 195 ∨ v 159 ∨ v 231 ∨ v 27 ∨ ¬ v 26 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u2x0 h.g56.c7523 (neg2 b271)
  have b13 : v 13 := u4x3 (d7895 v h) b76 b11 b5
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b7 : v 7 := u5x2 (d12747 v h) b276 b274 (neg2 b261) b270
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  exact u5x5 h.g17.c2083 b36 b37 b38 b39 b80

theorem d16310 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 35 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b19 : v 19 := u7x5 (d15599 v h) (neg2 b79) b25 b27 b35 (neg2 b33) b5
  exact u3x3 (d16283 v h) (neg2 b19) b5 (neg2 b225)

theorem d16311 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 124 ∨ v 35 ∨ v 37 ∨ ¬ v 79 ∨ ¬ v 74 ∨ v 73 ∨ ¬ v 34 ∨ ¬ v 69 ∨ v 27 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b38 : ¬ v 38 := u4x3 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34)
  have b39 : v 39 := u5x3 h.g16.c2003 b35 b37 b38 (neg2 b84)
  have b22 : v 22 := u5x0 h.g42.c5639 b38 b163 b199 b235
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  exact u5x5 h.g11.c1162 b6 (neg2 b69) b12 b14 b76

theorem d16312 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 275 ∨ v 163 ∨ v 199 ∨ v 235 ∨ ¬ v 84 ∨ v 35 ∨ ¬ v 79 ∨ v 73 ∨ ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b38 : v 38 := u5x2 h.g16.c1943 b35 b73 b75 (neg2 b84)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g6.c515 (neg2 b26) (neg2 b34) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b76 : v 76 := u6x2 (d14798 v h) b6 (neg2 b38) b75 (neg2 b33) b73
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b140 : ¬ v 140 := u5x1 h.g42.c5612 b22 b163 b199 b235
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d16313 (v : Nat → Prop) (h : Inputs v) : v 160 ∨ v 199 ∨ v 72 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : ¬ v 160 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b34 : v 34 := u7x0 (d16307 v h) b18 (neg2 b69) b27 b71 (neg2 b3) (neg2 b225)
  have b70 : ¬ v 70 := u5x0 (d16308 v h) (neg2 b69) b27 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u5x1 (d15330 v h) (neg2 b101) b109 b18 b27
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : v 21 := u5x1 h.g12.c1409 b18 b70 b71 b72
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b35 : ¬ v 35 := u15x0 (d16309 v h) b37 b10 (neg2 b79) (neg2 b74) b73 (neg2 b34) (neg2 b2) b123 b195 b159 b231 b27 (neg2 b26) (neg2 b225)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b19 : v 19 := u13x0 (d16311 v h) b124 b35 b37 (neg2 b79) (neg2 b74) b73 (neg2 b34) (neg2 b69) b27 (neg2 b26) (neg2 b3) (neg2 b225)
  have b5 : v 5 := u5x0 (d16310 v h) b35 (neg2 b79) b27 (neg2 b225)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b122 : ¬ v 122 := u5x1 h.g35.c4474 b18 b163 b199 b235
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b75 : v 75 := u15x0 (d16312 v h) (neg2 b275) b163 b199 b235 (neg2 b84) b35 (neg2 b79) b73 (neg2 b34) (neg2 b2) (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b43 : v 43 := u10x5 (d15749 v h) b261 b125 b155 b124 b267 b156 b154 b123 b6
  have b41 : v 41 := u17x14 (d15225 v h) b72 b68 (neg2 b20) b71 b124 b160 b78 (neg2 b106) b125 b161 b80 b123 b18 (neg2 b3) (neg2 b5) (neg2 b225)
  exact u4x4 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41) (neg2 b43)

theorem d16314 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 19 ∨ ¬ v 5 ∨ v 72 ∨ v 18 ∨ v 70 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  exact u7x7 (d15815 v h) b71 (neg2 b19) b42 (neg2 b43) b18 b72 b70

theorem d16315 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 18 ∨ ¬ v 69 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b70 : ¬ v 70 := u5x0 (d16308 v h) (neg2 b69) b27 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b111 : v 111 := u5x1 (d15330 v h) (neg2 b101) b109 b18 b27
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b34 : v 34 := u7x0 (d16307 v h) b18 (neg2 b69) b27 b71 (neg2 b3) (neg2 b225)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : v 21 := u5x1 h.g12.c1409 b18 b70 b71 b72
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b35 : ¬ v 35 := u15x0 (d16309 v h) b37 b10 (neg2 b79) (neg2 b74) b73 (neg2 b34) (neg2 b2) b123 b195 b159 b231 b27 (neg2 b26) (neg2 b225)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b5 : v 5 := u5x0 (d16310 v h) b35 (neg2 b79) b27 (neg2 b225)
  have b19 : v 19 := u13x0 (d16311 v h) b124 b35 b37 (neg2 b79) (neg2 b74) b73 (neg2 b34) (neg2 b69) b27 (neg2 b26) (neg2 b3) (neg2 b225)
  have b43 : ¬ v 43 := u7x0 (d16314 v h) (neg2 b19) (neg2 b5) b72 b18 b70 b71
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b199 : v 199 := u9x1 (d16313 v h) b160 b72 b18 (neg2 b69) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b41 : v 41 := u4x0 (d8512 v h) b43 (neg2 b225) (neg2 b199)
  have b42 : v 42 := u7x3 (d15682 v h) b72 b71 b70 b18 (neg2 b41) (neg2 b17)
  exact u4x4 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d16316 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 69 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b70 : ¬ v 70 := u5x0 (d16308 v h) (neg2 b69) b27 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b34 : v 34 := u7x0 (d16307 v h) b18 (neg2 b69) b27 b71 (neg2 b3) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b111 : v 111 := u5x1 (d15330 v h) (neg2 b101) b109 b18 b27
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b72 : v 72 := u7x0 (d16315 v h) b18 (neg2 b69) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b35 : ¬ v 35 := u4x3 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b83 : ¬ v 83 := u7x3 (d12514 v h) b78 (neg2 b3) (neg2 b17) b80 (neg2 b33) b77
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : ¬ v 90 := u5x3 (d10792 v h) (neg2 b101) (neg2 b50) b18 (neg2 b5)
  exact u2x2 h.g28.c3731 (neg2 b196) b90

theorem d16319 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 152 ∨ v 150 ∨ v 151 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inl z))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b149 : ¬ v 149 := u1x0 (d14333 v h) 
  exact u5x5 h.g25.c3457 (neg2 b153) b149 b150 b151 b152

theorem d16320 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 116 ∨ v 114 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u4x4 (d7748 v h) b1 b116 b114 (neg2 b67)

theorem d16321 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 116 ∨ v 115 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u4x4 (d8280 v h) b1 b116 b115 (neg2 b66)

theorem d16322 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 116 ∨ v 5 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u5x5 (d8553 v h) (neg2 b66) b116 b1 b17 b5

theorem d16324 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 114 ∨ v 115 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr z))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d16326 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 274 ∨ v 276 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u4x4 (d7787 v h) b1 b276 (neg2 b189) b274

theorem d16327 (v : Nat → Prop) (h : Inputs v) : v 274 ∨ v 275 ∨ v 276 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : ¬ v 274 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr z))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d16330 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 330 ∨ v 332 ∨ v 331 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inl z))
  have b332 : ¬ v 332 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  exact u5x5 h.g51.c7025 (neg2 b67) b329 b330 b331 b332

theorem d16332 (v : Nat → Prop) (h : Inputs v) : v 224 ∨ v 222 ∨ v 223 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b224 : ¬ v 224 := fun z => rejected (Or.inl z)
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d16334 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 359 ∨ v 360 ∨ v 358 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inl z))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  exact u5x5 h.g53.c7257 (neg2 b68) b357 b358 b359 b360

theorem d16336 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 302 ∨ v 303 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inl z))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  exact u5x5 h.g48.c6793 (neg2 b66) b301 b302 b303 b304

theorem d16337 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 188 ∨ v 186 ∨ v 187 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b185 : ¬ v 185 := u1x0 (d14334 v h) 
  exact u5x5 h.g28.c3689 (neg2 b189) b185 b186 b187 b188

theorem d16338 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u3x3 h.g46.c6546 (neg2 b275) (neg2 b189) b1

theorem d16339 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 114 ∨ v 115 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u4x4 (d8545 v h) b1 (neg2 b68) b114 b115

theorem d16340 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b151 : v 151 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u3x3 h.g25.c3442 (neg2 b151) (neg2 b67) b1

theorem d16341 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 152 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b152 : v 152 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u3x3 h.g25.c3450 (neg2 b152) (neg2 b68) b1

theorem d16343 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 359 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u3x3 h.g53.c7242 (neg2 b359) (neg2 b189) b1

theorem d16344 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 303 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b303 : v 303 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u3x3 h.g48.c6778 (neg2 b303) (neg2 b189) b1

theorem d16345 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 331 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b331 : v 331 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u3x3 h.g51.c7010 (neg2 b331) (neg2 b189) b1

theorem d16346 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u3x3 h.g23.c3210 (neg2 b115) (neg2 b67) b1

theorem d16348 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u3x3 h.g28.c3674 (neg2 b187) (neg2 b67) b1

theorem d16350 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 116 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u3x3 h.g23.c3218 (neg2 b116) (neg2 b68) b1

theorem d16352 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 188 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : v 188 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u3x3 h.g28.c3682 (neg2 b188) (neg2 b68) b1

theorem d16353 (v : Nat → Prop) (h : Inputs v) : v 274 ∨ v 275 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : ¬ v 274 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u4x4 (d8250 v h) b1 (neg2 b225) b275 b274

theorem d16355 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 276 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u3x3 h.g46.c6554 (neg2 b276) (neg2 b225) b1

theorem d16366 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 95 ∨ v 355 ∨ v 214 ∨ v 57 ∨ v 114 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  exact u7x7 (d9854 v h) (neg2 b95) b355 b57 b113 b214 b114 b49

theorem d16367 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 44 ∨ v 2 ∨ v 11 ∨ v 305 ∨ v 8 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  exact u8x8 (d10222 v h) b4 b11 b44 b273 (neg2 b132) b8 b305 b2

theorem d16369 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 305 ∨ v 4 ∨ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  exact u6x6 (d10001 v h) (neg2 b194) b11 b305 b4 b273 b2

theorem d16370 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 2 ∨ v 41 ∨ v 3 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  exact u6x6 (d10281 v h) b4 b11 b273 b41 b3 b2

theorem d16371 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 305 ∨ v 2 ∨ v 4 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  exact u6x6 (d10002 v h) (neg2 b230) b11 b305 b4 b273 b2

theorem d16373 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 75 ∨ v 17 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u5x5 (d12084 v h) (neg2 b75) b21 b17 (neg2 b74) b1

theorem d16376 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 75 ∨ v 17 ∨ v 114 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  exact u5x5 (d11743 v h) b17 (neg2 b75) b114 b113 (neg2 b76)

theorem d16389 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 34 ∨ v 72 ∨ v 70 ∨ v 17 ∨ ¬ v 74 ∨ ¬ v 35 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  exact u10x10 (d12045 v h) b17 b34 (neg2 b35) (neg2 b19) (neg2 b74) (neg2 b76) b72 b70 b1 b113

theorem d16402 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 107 ∨ ¬ v 6 ∨ v 3 ∨ v 9 ∨ v 225 ∨ ¬ v 10 ∨ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b188 : ¬ v 188 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b185 : ¬ v 185 := u1x0 (d14334 v h) 
  exact u9x9 (d11860 v h) b37 b225 b188 b9 (neg2 b10) b185 b3 (neg2 b6) (neg2 b107)

theorem d16405 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 9 ∨ ¬ v 10 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 107 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u8x8 (d11865 v h) (neg2 b72) b1 b9 (neg2 b10) b3 (neg2 b6) (neg2 b107) b33

theorem d16437 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 75 ∨ v 17 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  exact u5x5 (d11505 v h) b17 (neg2 b75) b113 (neg2 b74) (neg2 b76)

theorem d16438 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 115 ∨ v 17 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  exact u5x5 (d10984 v h) b17 (neg2 b74) b115 (neg2 b76) b113

theorem d16442 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 153 ∨ v 34 ∨ v 274 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u6x6 (d11051 v h) (neg2 b194) b274 b2 b34 b1 b153

theorem d16443 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 57 ∨ v 66 ∨ ¬ v 19 ∨ ¬ v 94 ∨ ¬ v 35 ∨ v 17 ∨ v 33 ∨ ¬ v 74 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u11x11 (d11947 v h) (neg2 b35) b66 b1 b17 b57 (neg2 b19) (neg2 b59) (neg2 b74) b40 b33 (neg2 b94)

theorem d16445 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 10 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  exact u5x5 (d11874 v h) (neg2 b72) b10 b1 b3 (neg2 b70)

theorem d16472 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 11 ∨ v 12 ∨ v 194 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  exact u6x6 (d13966 v h) b46 b273 b12 b194 b11 b2

theorem d16475 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 157 ∨ v 3 ∨ ¬ v 25 ∨ v 26 ∨ v 34 ∨ ¬ v 73 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  exact u9x9 (d12368 v h) b4 (neg2 b157) b34 b26 b113 (neg2 b58) b3 (neg2 b73) (neg2 b25)

theorem d16494 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 10 ∨ v 266 ∨ v 265 ∨ v 276 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  exact u6x6 (d12257 v h) b265 b266 b276 b273 b10 b21

theorem d16502 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ v 275 ∨ v 243 ∨ v 171 ∨ v 21 ∨ v 242 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : ¬ v 170 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  exact u8x8 (d12963 v h) (neg2 b74) b275 b243 b171 b170 b242 b21 b273

theorem d16518 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 10 ∨ v 21 ∨ ¬ v 79 ∨ ¬ v 2 ∨ v 27 ∨ ¬ v 26 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b276 : ¬ v 276 := u2x1 (d16355 v h) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b270 : ¬ v 270 := u2x0 h.g56.c7523 (neg2 b271)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b7 : v 7 := u5x2 (d12747 v h) b276 b274 (neg2 b261) b270
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  exact u3x3 h.g52.c7112 (neg2 b343) (neg2 b204) b28

theorem d16519 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 5 ∨ v 10 ∨ ¬ v 37 ∨ v 72 ∨ v 160 ∨ ¬ v 35 ∨ v 70 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b41 : ¬ v 41 := u4x2 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  exact u9x9 (d15773 v h) b42 b160 b45 b10 b21 b70 b72 b41 (neg2 b225)

theorem d16520 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 43 ∨ ¬ v 37 ∨ v 124 ∨ v 196 ∨ ¬ v 79 ∨ ¬ v 2 ∨ v 123 ∨ v 195 ∨ v 231 ∨ v 27 ∨ ¬ v 26 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b276 : ¬ v 276 := u2x1 (d16355 v h) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b172 : ¬ v 172 := u5x2 h.g40.c5269 b21 b127 b199 b235
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b163 : v 163 := u5x2 h.g40.c5260 b21 b127 b199 b235
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b41 : ¬ v 41 := u4x2 h.g7.c620 (neg2 b33) (neg2 b37) (neg2 b45)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b204 : v 204 := u4x0 (d8039 v h) b25 (neg2 b225) b41
  have b7 : v 7 := u5x2 (d12747 v h) b276 b274 (neg2 b261) b270
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  exact u3x3 h.g52.c7112 (neg2 b343) (neg2 b204) b28

theorem d16522 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 235 ∨ v 199 ∨ v 163 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d16523 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 199 ∨ v 163 ∨ v 76 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b12 : ¬ v 12 := u6x0 (d16522 v h) b235 b199 b163 (neg2 b3) (neg2 b225)
  have b14 : v 14 := u5x3 h.g11.c1162 b6 (neg2 b69) b12 b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  exact u5x5 h.g43.c5964 b23 b39 b163 b199 b235

theorem d16524 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 127 ∨ v 43 ∨ v 277 ∨ v 4 ∨ ¬ v 69 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b194 : v 194 := u5x3 h.g37.c4737 b6 (neg2 b127) b43 (neg2 b235)
  have b279 : v 279 := u5x3 h.g46.c6594 (neg2 b69) b277 b278 b280
  exact u3x3 h.g46.c6580 (neg2 b279) (neg2 b194) b4

theorem d16525 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 35 ∨ ¬ v 69 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b70 : ¬ v 70 := u5x0 (d16308 v h) (neg2 b69) b27 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b18 : v 18 := u6x0 (d16316 v h) (neg2 b69) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b276 : ¬ v 276 := u2x1 (d16355 v h) (neg2 b225)
  have b37 : v 37 := u5x1 h.g16.c1897 b34 b70 b71 b72
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b5 : v 5 := u8x0 (d16518 v h) b10 b21 (neg2 b79) (neg2 b2) b27 (neg2 b26) (neg2 b225)
  have b9 : ¬ v 9 := u4x1 h.g1.c99 (neg2 b5) (neg2 b35) (neg2 b37)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b43 : ¬ v 43 := u9x0 (d16519 v h) (neg2 b5) b10 (neg2 b37) b72 b160 (neg2 b35) b70 (neg2 b225)
  have b88 : ¬ v 88 := u13x0 (d16520 v h) b43 (neg2 b37) b124 b196 (neg2 b79) (neg2 b2) b123 b195 b231 b27 (neg2 b26) (neg2 b225)
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u5x3 (d16494 v h) b21 b10 b266 b276
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b235 : ¬ v 235 := u7x0 (d16524 v h) (neg2 b127) b43 b277 b4 (neg2 b69) b6
  have b199 : v 199 := u7x1 (d16523 v h) b235 b163 b76 (neg2 b69) (neg2 b3) (neg2 b225)
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b230 : v 230 := u5x4 h.g37.c4739 b6 (neg2 b127) b43 (neg2 b199)
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  exact u3x3 h.g46.c6588 (neg2 b280) (neg2 b230) b4

theorem d16526 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 69 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b70 : ¬ v 70 := u5x0 (d16308 v h) (neg2 b69) b27 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b72 : v 72 := u7x0 (d16525 v h) (neg2 b35) (neg2 b69) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u11x11 (d15836 v h) b19 b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6

theorem d16527 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b70 : ¬ v 70 := u5x0 (d16308 v h) (neg2 b69) b27 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b18 : v 18 := u6x0 (d16316 v h) (neg2 b69) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b35 : ¬ v 35 := u6x0 (d16526 v h) (neg2 b69) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b5 : v 5 := u5x0 (d16310 v h) b35 (neg2 b79) b27 (neg2 b225)
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u7x7 (d16523 v h) b235 b199 b163 b76 (neg2 b69) (neg2 b3) (neg2 b225)

theorem d16528 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 231 ∨ v 126 ∨ v 162 ∨ v 234 ∨ v 198 ∨ v 18 ∨ v 19 ∨ v 160 ∨ v 196 ∨ v 124 ∨ v 106 ∨ v 27 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u5x5 h.g35.c4447 b18 b127 b163 b199 b235

theorem d16529 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 166 ∨ v 202 ∨ v 238 ∨ ¬ v 80 ∨ v 20 ∨ ¬ v 8 ∨ v 111 ∨ ¬ v 72 ∨ v 74 ∨ ¬ v 70 ∨ v 27 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inl z))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u5x1 h.g10.c1121 b6 (neg2 b70) b75 (neg2 b72)
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b200 : ¬ v 200 := u3x0 h.g29.c3759 (neg2 b73) b20
  have b236 : ¬ v 236 := u3x0 h.g31.c3991 (neg2 b73) b20
  have b164 : ¬ v 164 := u3x0 h.g26.c3527 (neg2 b73) b20
  have b28 : ¬ v 28 := u4x2 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b29)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  exact u4x4 (d8020 v h) b240 b168 b204 b25

theorem d16530 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 114 ∨ ¬ v 72 ∨ v 74 ∨ ¬ v 35 ∨ ¬ v 70 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b80 : v 80 := u6x0 (d15481 v h) b79 (neg2 b8) b25 (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b75 : v 75 := u13x0 (d16529 v h) b166 b202 b238 (neg2 b80) b20 (neg2 b8) b111 (neg2 b72) b74 (neg2 b70) b27 (neg2 b225)
  have b73 : ¬ v 73 := u10x0 (d16227 v h) (neg2 b75) b126 b162 b234 b198 b19 b160 b196 b124
  have b78 : v 78 := u8x4 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b79 (neg2 b33) (neg2 b3)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b223 : v 223 := u4x2 (d16332 v h) b224 b222 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b59 : v 59 := u3x2 h.g22.c3150 (neg2 b107) (neg2 b95)
  exact u4x4 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57) (neg2 b59)

theorem d16531 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 18 ∨ ¬ v 35 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u5x0 (d16527 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b72 : v 72 := u6x0 (d16292 v h) b34 b18 b69 b71 (neg2 b225)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b79 : v 79 := u9x0 (d16530 v h) b114 (neg2 b72) b74 (neg2 b35) (neg2 b70) b27 (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b231 : v 231 := u14x1 (d16528 v h) (neg2 b79) b126 b162 b234 b198 b18 b19 b160 b196 b124 b106 b27 (neg2 b17)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  exact u3x3 (d15865 v h) (neg2 b231) (neg2 b105) (neg2 b17)

theorem d16532 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 5 ∨ v 72 ∨ ¬ v 34 ∨ ¬ v 35 ∨ v 69 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  exact u7x7 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b72 b69

theorem d16533 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 162 ∨ v 72 ∨ ¬ v 34 ∨ v 18 ∨ ¬ v 35 ∨ v 69 ∨ v 27 ∨ v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b76 : ¬ v 76 := u3x1 h.g26.c3518 (neg2 b162) b19
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u3x1 (d16353 v h) b274 (neg2 b225)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b43 : ¬ v 43 := u7x0 (d16532 v h) (neg2 b5) b72 (neg2 b34) (neg2 b35) b69 b71
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b230 : v 230 := u5x4 h.g36.c4709 b6 b122 b43 b194
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  exact u5x5 h.g35.c4457 b18 b127 (neg2 b158) b199 (neg2 b230)

theorem d16534 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 72 ∨ v 18 ∨ ¬ v 35 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : v 34 := u7x0 (d16531 v h) b18 (neg2 b35) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16527 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b79 : ¬ v 79 := u10x0 (d16533 v h) (neg2 b162) b72 (neg2 b34) b18 (neg2 b35) b69 b27 b71 (neg2 b225)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  exact u6x6 (d15481 v h) b80 b79 (neg2 b8) b25 (neg2 b3) (neg2 b225)

theorem d16535 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 72 ∨ ¬ v 34 ∨ ¬ v 35 ∨ v 69 ∨ v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b43 : ¬ v 43 := u7x0 (d16532 v h) (neg2 b5) b72 (neg2 b34) (neg2 b35) b69 b71
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b275 : v 275 := u3x1 (d16353 v h) b274 (neg2 b225)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b59 : v 59 := u5x4 h.g37.c4711 b6 b122 b43 b194
  have b58 : ¬ v 58 := u4x2 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b59)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  exact u5x5 h.g20.c2836 b58 b69 b62 b71 b72

theorem d16536 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 18 ∨ ¬ v 35 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : v 34 := u7x0 (d16531 v h) b18 (neg2 b35) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16527 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b162 : ¬ v 162 := u8x0 (d16534 v h) b72 b18 (neg2 b35) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b5 : ¬ v 5 := u7x0 (d16535 v h) b72 (neg2 b34) (neg2 b35) b69 b71 (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b78 : v 78 := u8x4 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b79 (neg2 b33) (neg2 b3)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b314 : v 314 := u5x2 h.g49.c6892 (neg2 b78) b313 b315 b316
  exact u2x2 h.g49.c6868 (neg2 b314) b176

theorem d16537 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 35 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16527 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b34 : v 34 := u7x0 (d16531 v h) b18 (neg2 b35) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b72 : v 72 := u7x0 (d16536 v h) b18 (neg2 b35) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b5 : v 5 := u4x0 (d16295 v h) (neg2 b72) (neg2 b70) (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u5x1 h.g10.c1121 b6 (neg2 b70) b75 (neg2 b72)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b79 : ¬ v 79 := u14x0 (d16528 v h) b231 b126 b162 b234 b198 b18 b19 b160 b196 b124 b106 b27 (neg2 b17)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b114 : v 114 := u9x1 (d16530 v h) b79 (neg2 b72) b74 (neg2 b35) (neg2 b70) b27 (neg2 b3) (neg2 b225)
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  exact u2x2 h.g22.c3168 (neg2 b110) b78

theorem d16538 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 126 ∨ v 162 ∨ v 234 ∨ v 198 ∨ v 34 ∨ v 19 ∨ v 69 ∨ v 27 ∨ v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u5x5 h.g42.c5585 b22 b127 b163 b199 b235

theorem d16539 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16527 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b18 : v 18 := u6x0 (d16537 v h) (neg2 b35) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b72 : v 72 := u5x0 (d16303 v h) (neg2 b18) b69 b71 (neg2 b225)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b5 : v 5 := u4x0 (d16295 v h) (neg2 b72) (neg2 b70) (neg2 b225)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b79 : ¬ v 79 := u11x0 (d16538 v h) b126 b162 b234 b198 b34 b19 b69 b27 b71 (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  have b74 : v 74 := u9x3 (d16530 v h) b79 b114 (neg2 b72) (neg2 b35) (neg2 b70) b27 (neg2 b3) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b110 : ¬ v 110 := u5x0 (d14912 v h) (neg2 b70) (neg2 b74) (neg2 b3) (neg2 b17)
  have b24 : v 24 := u5x4 h.g13.c1447 b20 b77 (neg2 b74) b79
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b84 : ¬ v 84 := u3x1 h.g22.c3188 (neg2 b112) b36
  have b38 : v 38 := u5x2 h.g15.c1863 b34 b69 b71 b40
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b137 : ¬ v 137 := u2x0 (d7942 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  exact u10x10 (d11808 v h) b22 b139 b211 b247 (neg2 b75) b6 b209 b245 b12 b137

theorem d16540 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 34 ∨ v 18 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u5x0 (d16527 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b72 : v 72 := u6x0 (d16292 v h) b34 b18 b69 b71 (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b35 : ¬ v 35 := u5x0 (d16539 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b76 : ¬ v 76 := u5x4 h.g12.c1374 b18 b69 b22 b71
  have b75 : ¬ v 75 := u9x4 (d16127 v h) (neg2 b73) b247 b139 b211 b22 b12 b137 b6
  have b37 : v 37 := u5x1 h.g16.c1978 b35 b74 b75 b76
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  exact u4x4 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33) (neg2 b37)

theorem d16541 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 18 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : ¬ v 35 := u5x0 (d16539 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16527 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b72 : v 72 := u6x0 (d16292 v h) b34 b18 b69 b71 (neg2 b225)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b79 : ¬ v 79 := u7x0 (d16540 v h) b34 b18 (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b80 : v 80 := u6x0 (d15481 v h) b79 (neg2 b8) b25 (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b105 : v 105 := u5x4 (d15613 v h) (neg2 b115) b25 b27 b35
  have b110 : v 110 := u4x1 (d12617 v h) (neg2 b115) b35 b25
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b42 : v 42 := u5x2 h.g35.c4519 b18 b34 b199 b235
  have b168 : ¬ v 168 := u5x2 h.g39.c5079 b20 b36 b199 b235
  have b44 : v 44 := u5x2 h.g39.c5088 b20 b36 b199 b235
  have b163 : v 163 := u5x2 h.g35.c4501 b18 b34 b199 b235
  have b204 : v 204 := u4x1 (d8021 v h) b168 b25 (neg2 b225)
  have b28 : ¬ v 28 := u4x1 h.g6.c541 (neg2 b26) (neg2 b42) (neg2 b44)
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  exact u5x5 h.g49.c6892 (neg2 b78) b313 b314 b315 b316

theorem d16542 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 123 ∨ v 118 ∨ ¬ v 79 ∨ v 119 ∨ v 18 ∨ v 35 ∨ v 124 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b114 : v 114 := u3x1 (d16324 v h) b116 b115
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b83 : ¬ v 83 := u7x3 (d12514 v h) b78 (neg2 b3) (neg2 b17) b80 (neg2 b33) b77
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b342 : v 342 := u5x2 h.g52.c7124 (neg2 b79) b341 b343 b344
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b180 : v 180 := u2x1 h.g52.c7100 (neg2 b342)
  have b8 : v 8 := u3x1 (d12732 v h) b261 (neg2 b168)
  have b28 : v 28 := u3x2 h.g52.c7104 (neg2 b342) (neg2 b168)
  have b14 : v 14 := u3x1 (d12719 v h) (neg2 b180) b261
  have b31 : v 31 := u3x2 h.g45.c6510 (neg2 b270) (neg2 b180)
  exact u4x4 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b28) (neg2 b31)

theorem d16543 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 21 ∨ ¬ v 75 ∨ v 37 ∨ v 163 ∨ v 159 ∨ v 19 ∨ v 162 ∨ v 123 ∨ v 231 ∨ v 233 ∨ v 35 ∨ v 160 ∨ v 124 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : v 235 := u5x4 h.g40.c5314 b21 b37 b163 b199
  have b126 : v 126 := u9x5 (d16126 v h) b19 b267 (neg2 b75) b159 b162 b160 b124 b123
  have b234 : v 234 := u4x3 (d12728 v h) (neg2 b235) b231 b233
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  exact u3x3 h.g31.c3984 (neg2 b234) (neg2 b84) b35

theorem d16544 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 162 ∨ v 123 ∨ v 231 ∨ v 195 ∨ ¬ v 73 ∨ ¬ v 79 ∨ ¬ v 34 ∨ v 74 ∨ v 35 ∨ v 160 ∨ v 196 ∨ v 124 ∨ v 27 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b75 : v 75 := u5x3 h.g16.c1978 b35 b37 b74 b76
  have b39 : v 39 := u5x3 h.g16.c1984 b35 b37 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b10 : v 10 := u5x1 h.g11.c1171 b6 b74 b14 b76
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b199 : v 199 := u14x0 (d16543 v h) b21 (neg2 b75) b37 b163 b159 b19 b162 b123 b231 b233 b35 b160 b124
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b342 : v 342 := u5x2 h.g52.c7124 (neg2 b79) b341 b343 b344
  have b180 : ¬ v 180 := u3x1 h.g45.c6510 (neg2 b270) b31
  exact u2x2 h.g52.c7100 (neg2 b342) b180

theorem d16545 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 105 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b41 : ¬ v 41 := u4x2 (d15685 v h) (neg2 b159) (neg2 b105) (neg2 b17)
  exact u2x2 (d7929 v h) (neg2 b85) b41

theorem d16546 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 176 ∨ ¬ v 127 ∨ v 11 ∨ ¬ v 19 ∨ ¬ v 22 ∨ v 4 ∨ ¬ v 70 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b276 : ¬ v 276 := u2x1 (d16355 v h) (neg2 b225)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u3x1 (d16353 v h) b274 (neg2 b225)
  have b189 : ¬ v 189 := u3x0 (d16326 v h) b274 b276
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b46 : v 46 := u5x2 h.g41.c5496 b11 b38 b189 (neg2 b248)
  have b153 : v 153 := u5x2 h.g41.c5478 b11 b38 b189 (neg2 b248)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b43 : ¬ v 43 := u4x2 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b46)
  have b49 : v 49 := u3x2 (d9547 v h) (neg2 b153) (neg2 b225)
  have b51 : v 51 := u5x3 h.g37.c4742 b6 (neg2 b127) b43 b230
  exact u4x4 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b49) (neg2 b51)

theorem d16547 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 163 ∨ v 11 ∨ ¬ v 19 ∨ v 123 ∨ v 231 ∨ v 233 ∨ v 125 ∨ ¬ v 22 ∨ v 4 ∨ v 35 ∨ ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b10 : v 10 := u9x0 (d16546 v h) b176 (neg2 b127) b11 (neg2 b19) (neg2 b22) b4 (neg2 b70) (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  exact u5x5 h.g40.c5314 b21 b37 b163 b199 b235

theorem d16548 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 22 ∨ ¬ v 34 ∨ v 74 ∨ v 18 ∨ v 35 ∨ ¬ v 70 ∨ v 27 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b5 : v 5 := u8x0 (d16299 v h) b35 (neg2 b34) b74 b18 (neg2 b70) (neg2 b3) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b162 : ¬ v 162 := u11x0 (d16542 v h) b123 b118 (neg2 b79) b119 b18 b35 b124 b27 (neg2 b3) (neg2 b225)
  have b19 : v 19 := u17x0 (d16544 v h) b162 b123 b231 b195 (neg2 b73) (neg2 b79) (neg2 b34) b74 b35 b160 b196 b124 b27 (neg2 b26) (neg2 b3) (neg2 b225)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b159 : ¬ v 159 := u3x0 (d16545 v h) (neg2 b105) (neg2 b17)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : v 199 := u14x0 (d16547 v h) b163 b11 (neg2 b19) b123 b231 b233 b125 (neg2 b22) b4 b35 (neg2 b70) (neg2 b3) (neg2 b225)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b342 : v 342 := u5x2 h.g52.c7124 (neg2 b79) b341 b343 b344
  have b80 : ¬ v 80 := u3x1 h.g29.c3751 (neg2 b198) b27
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b180 : v 180 := u2x1 h.g52.c7100 (neg2 b342)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b28 : v 28 := u3x2 h.g52.c7104 (neg2 b342) (neg2 b168)
  have b31 : v 31 := u3x2 h.g45.c6510 (neg2 b270) (neg2 b180)
  have b114 : v 114 := u3x1 (d16324 v h) b116 b115
  have b36 : ¬ v 36 := u4x3 h.g6.c513 (neg2 b26) (neg2 b28) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  exact u5x5 h.g16.c2011 b36 b77 b78 b39 b80

theorem d16549 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  exact u6x6 (d15481 v h) b80 b79 (neg2 b8) b25 (neg2 b3) (neg2 b225)

theorem d16550 (v : Nat → Prop) (h : Inputs v) : v 105 ∨ v 79 ∨ v 35 ∨ ¬ v 70 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : ¬ v 105 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b80 : v 80 := u5x0 (d16549 v h) b79 (neg2 b70) (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b115 : ¬ v 115 := u5x0 (d15613 v h) b25 b27 b35 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b114 : v 114 := u3x1 (d16324 v h) b116 b115
  have b78 : v 78 := u8x4 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b79 (neg2 b33) (neg2 b3)
  exact u3x3 h.g23.c3205 (neg2 b114) (neg2 b78) b25

theorem d16552 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 35 ∨ ¬ v 70 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u5x0 (d16549 v h) b79 (neg2 b70) (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b105 : v 105 := u7x0 (d16550 v h) b79 b35 (neg2 b70) b27 (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u2x1 h.g56.c7476 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b159 : ¬ v 159 := u3x0 (d16545 v h) (neg2 b105) (neg2 b17)
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u5x5 h.g39.c5070 b20 b36 b163 b199 b235

theorem d16553 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 123 ∨ v 159 ∨ v 231 ∨ v 195 ∨ v 233 ∨ v 125 ∨ v 197 ∨ v 161 ∨ v 160 ∨ v 196 ∨ v 124 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : v 127 := u4x0 h.g36.c4609 b163 b199 b235
  exact u5x5 h.g24.c3291 (neg2 b127) b123 b124 b125 b126

theorem d16554 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b27 : ¬ v 27 := u5x0 (d16304 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16527 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b35 : ¬ v 35 := u5x0 (d16539 v h) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b79 : v 79 := u6x0 (d16552 v h) b35 (neg2 b70) b27 (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b159 : ¬ v 159 := u3x0 (d16545 v h) (neg2 b105) (neg2 b17)
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b72 : ¬ v 72 := u13x0 (d16553 v h) b123 b159 b231 b195 b233 b125 b197 b161 b160 b196 b124 b6
  have b18 : ¬ v 18 := u5x1 (d16303 v h) b72 b69 b71 (neg2 b225)
  have b74 : ¬ v 74 := u5x2 h.g12.c1364 b18 b69 b71 b72
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b34 : v 34 := u6x0 (d16541 v h) b18 (neg2 b26) b71 (neg2 b3) (neg2 b225)
  exact u11x11 (d16548 v h) (neg2 b79) (neg2 b22) (neg2 b34) b74 b18 b35 (neg2 b70) b27 (neg2 b26) (neg2 b3) (neg2 b225)

theorem d16555 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 115 ∨ ¬ v 69 ∨ v 34 ∨ v 18 ∨ v 19 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  exact u5x5 h.g16.c2012 b36 b77 b78 b39 (neg2 b84)

theorem d16556 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 163 ∨ v 38 ∨ v 22 ∨ ¬ v 12 ∨ v 155 ∨ ¬ v 72 ∨ v 156 ∨ ¬ v 69 ∨ v 34 ∨ v 18 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b62 : v 62 := u5x4 h.g42.c5641 b22 b38 b163 b199
  have b58 : v 58 := u5x4 h.g35.c4503 b18 b34 b163 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b4 : ¬ v 4 := u4x0 h.g4.c347 (neg2 b12) (neg2 b58) (neg2 b62)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  exact u2x2 (d12718 v h) b261 b158

theorem d16557 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 5 ∨ ¬ v 197 ∨ v 163 ∨ ¬ v 2 ∨ v 34 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b233 : v 233 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b95 : v 95 := u2x1 h.g31.c3971 (neg2 b233)
  have b51 : v 51 := u3x2 h.g31.c3978 (neg2 b233) (neg2 b91)
  have b59 : v 59 := u3x2 h.g29.c3746 (neg2 b197) (neg2 b95)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  exact u5x5 h.g35.c4509 b18 b34 b163 b50 b58

theorem d16558 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 75 ∨ v 196 ∨ v 155 ∨ v 191 ∨ v 227 ∨ v 119 ∨ v 118 ∨ v 73 ∨ ¬ v 2 ∨ ¬ v 72 ∨ v 10 ∨ v 156 ∨ v 192 ∨ v 120 ∨ v 228 ∨ ¬ v 69 ∨ v 34 ∨ v 18 ∨ ¬ v 35 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b199 : v 199 := u12x0 (d16556 v h) b163 b38 b22 (neg2 b12) b155 (neg2 b72) b156 (neg2 b69) b34 b18 b6
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b5 : v 5 := u4x0 (d15761 v h) (neg2 b199) b10 (neg2 b225)
  have b233 : ¬ v 233 := u7x0 (d16557 v h) (neg2 b5) (neg2 b197) b163 (neg2 b2) b34 b18
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b50 : v 50 := u5x3 h.g35.c4507 b18 b34 b163 b235
  have b54 : v 54 := u5x3 h.g42.c5645 b22 b38 b163 b235
  have b49 : ¬ v 49 := u4x2 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b54)
  have b4 : ¬ v 4 := u4x0 h.g3.c319 (neg2 b12) (neg2 b50) (neg2 b54)
  have b41 : v 41 := u4x2 (d8045 v h) (neg2 b225) b25 b49
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b76 : v 76 := u8x1 (d10763 v h) b75 b43 (neg2 b41) b73 (neg2 b69) b6 (neg2 b3)
  exact u14x14 (d16218 v h) (neg2 b76) b118 b190 b226 b154 b228 b192 b156 b120 b155 b227 b191 b119 b18

theorem d16559 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 69 ∨ v 34 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b70 : ¬ v 70 := u9x0 (d16555 v h) b115 (neg2 b69) b34 b18 b19 b26 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b10 : ¬ v 10 := u7x0 (d16282 v h) b34 b18 b70 b71 (neg2 b3) (neg2 b225)
  have b72 : v 72 := u6x0 (d16306 v h) b70 b34 b18 b71 (neg2 b225)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b171 : ¬ v 171 := u3x0 h.g27.c3575 (neg2 b72) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b75 : ¬ v 75 := u13x0 (d15706 v h) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123
  have b163 : v 163 := u22x0 (d16558 v h) b75 b196 b155 b191 b227 b119 b118 b73 (neg2 b2) (neg2 b72) b10 b156 b192 b120 b228 (neg2 b69) b34 b18 (neg2 b35) (neg2 b3) (neg2 b225)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b37 : v 37 := u5x1 h.g16.c1898 b34 b70 b71 (neg2 b84)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  exact u10x10 (d16237 v h) (neg2 b79) b135 b207 b243 b171 b205 b241 b169 b29 b133

theorem d16560 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 79 ∨ v 105 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  exact u8x8 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b33) (neg2 b3)

theorem d16561 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 34 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b79 : ¬ v 79 := u9x0 (d16559 v h) (neg2 b69) b34 b18 (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b70 : ¬ v 70 := u7x0 (d16560 v h) b79 b105 b18 b26 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b72 : v 72 := u6x0 (d16306 v h) b70 b34 b18 b71 (neg2 b225)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b20 : v 20 := u5x2 (d15233 v h) (neg2 b74) b109 b111 b18
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b75 : ¬ v 75 := u13x0 (d15706 v h) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b80 : v 80 := u8x0 (d15472 v h) (neg2 b20) b79 (neg2 b69) b8 b25 (neg2 b3) (neg2 b225)
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b40 : v 40 := u5x4 h.g17.c2025 b36 b77 b38 b79
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b223 : v 223 := u4x2 (d16332 v h) b224 b222 (neg2 b225)
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b21 : v 21 := u5x1 h.g12.c1411 b18 b70 b71 b24
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b61 : ¬ v 61 := u4x3 h.g5.c480 (neg2 b17) (neg2 b21) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  exact u5x5 h.g21.c2973 b59 b61 b62 b75 b64

theorem d16562 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 72 ∨ v 69 ∨ v 34 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : v 5 := u4x0 (d16295 v h) (neg2 b72) (neg2 b70) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g6.c520 (neg2 b27) (neg2 b35) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  exact u6x6 (d7684 v h) (neg2 b79) b211 b247 b175 b30 b11

theorem d16563 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b69 : ¬ v 69 := u8x0 (d16561 v h) b34 b18 (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b72 : v 72 := u6x0 (d16292 v h) b34 b18 b69 b71 (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : ¬ v 79 := u9x0 (d16562 v h) (neg2 b72) b69 b34 (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b105 : v 105 := u7x2 (d16560 v h) (neg2 b70) b79 b18 b26 (neg2 b3) (neg2 b225)
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b107 : ¬ v 107 := u2x1 h.g56.c7476 (neg2 b105)
  exact u2x2 (d7536 v h) (neg2 b112) b107

theorem d16564 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 79 ∨ ¬ v 69 ∨ v 4 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b80 : ¬ v 80 := u7x1 (d15391 v h) b4 (neg2 b70) b118 (neg2 b79) b26 b154
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b76 : ¬ v 76 := u14x0 (d16218 v h) b118 b190 b226 b154 b228 b192 b156 b120 b155 b227 b191 b119 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  exact u5x5 h.g16.c2011 b36 b77 b78 b39 b80

theorem d16565 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 5 ∨ ¬ v 2 ∨ ¬ v 34 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u2x1 (d16355 v h) (neg2 b225)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b199 : ¬ v 199 := u4x1 (d15761 v h) b5 b10 (neg2 b225)
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b230 : v 230 := u5x4 h.g40.c5236 b10 b37 b158 (neg2 b208)
  have b42 : v 42 := u5x2 h.g35.c4493 b18 (neg2 b122) b199 (neg2 b230)
  have b41 : ¬ v 41 := u4x2 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b42)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b204 : v 204 := u4x0 (d8039 v h) b25 (neg2 b225) b41
  have b44 : v 44 := u9x0 (d14880 v h) (neg2 b204) b378 b322 b350 b376 b348 b320 b85
  have b7 : v 7 := u3x2 h.g46.c6549 (neg2 b275) (neg2 b204)
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d16566 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 69 ∨ ¬ v 34 ∨ v 18 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b70 : ¬ v 70 := u8x0 (d16564 v h) (neg2 b79) (neg2 b69) b4 b18 b26 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b21 : ¬ v 21 := u7x0 (d16565 v h) b5 (neg2 b2) (neg2 b34) b18 (neg2 b3) (neg2 b225)
  have b72 : v 72 := u5x4 h.g12.c1409 b18 b21 b70 b71
  have b24 : v 24 := u5x4 h.g12.c1411 b18 b21 b70 b71
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g44.c6154 b16 b122 b158 b194 b230

theorem d16567 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 34 ∨ v 18 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b79 : ¬ v 79 := u8x0 (d16566 v h) (neg2 b69) (neg2 b34) b18 (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b70 : ¬ v 70 := u7x0 (d16560 v h) b79 b105 b18 b26 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b21 : ¬ v 21 := u7x0 (d16565 v h) b5 (neg2 b2) (neg2 b34) b18 (neg2 b3) (neg2 b225)
  have b20 : v 20 := u5x2 (d15233 v h) (neg2 b74) b109 b111 b18
  have b72 : v 72 := u5x4 h.g12.c1409 b18 b21 b70 b71
  have b24 : v 24 := u5x4 h.g12.c1411 b18 b21 b70 b71
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  have b12 : v 12 := u5x2 h.g11.c1211 b8 b77 b79 (neg2 b72)
  have b38 : v 38 := u5x2 h.g17.c2025 b36 b77 b79 b40
  exact u4x4 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33) (neg2 b38)

theorem d16568 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 75 ∨ v 12 ∨ v 21 ∨ v 38 ∨ ¬ v 22 ∨ v 5 ∨ ¬ v 34 ∨ v 18 ∨ v 19 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u2x1 (d16355 v h) (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b339 : ¬ v 339 := u3x0 h.g51.c7080 (neg2 b208) b21
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b230 : ¬ v 230 := u3x1 h.g51.c7085 (neg2 b340) b18
  have b235 : ¬ v 235 := u3x1 h.g51.c7086 (neg2 b340) b19
  have b54 : v 54 := u5x3 h.g42.c5564 b12 b38 b158 b230
  have b42 : v 42 := u5x2 h.g35.c4492 b18 (neg2 b122) b199 b235
  have b49 : ¬ v 49 := u4x2 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b54)
  have b41 : ¬ v 41 := u4x2 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b42)
  exact u4x4 (d8045 v h) (neg2 b225) b25 b41 b49

theorem d16570 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 79 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b34 : v 34 := u7x0 (d16563 v h) b18 (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b69 : ¬ v 69 := u7x0 (d16567 v h) (neg2 b34) b18 (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b276 : ¬ v 276 := u2x1 (d16355 v h) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b5 : ¬ v 5 := u7x0 (d16535 v h) b72 (neg2 b34) (neg2 b35) b69 b71 (neg2 b225)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b2 : v 2 := u4x0 (d15569 v h) b18 b5 (neg2 b225)
  have b21 : ¬ v 21 := u7x0 (d16565 v h) b5 (neg2 b2) (neg2 b34) b18 (neg2 b3) (neg2 b225)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b199 : v 199 := u11x0 (d16568 v h) (neg2 b75) b12 b21 b38 (neg2 b22) b5 (neg2 b34) b18 b19 (neg2 b225)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b274 : v 274 := u3x0 (d16353 v h) b275 (neg2 b225)
  have b261 : ¬ v 261 := u4x3 (d12763 v h) b276 b275 b5
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6475 (neg2 b172) b21
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b20 : ¬ v 20 := u4x2 (d14764 v h) (neg2 b343) (neg2 b271) (neg2 b267)
  exact u3x3 h.g45.c6482 (neg2 b267) (neg2 b204) b20

theorem d16571 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : v 34 := u7x0 (d16563 v h) b18 (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b69 : ¬ v 69 := u7x0 (d16567 v h) (neg2 b34) b18 (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b72 : v 72 := u8x0 (d16570 v h) (neg2 b79) b18 (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b5 : v 5 := u4x0 (d16295 v h) (neg2 b72) (neg2 b70) (neg2 b225)
  have b2 : v 2 := u4x3 (d13114 v h) b4 (neg2 b72) b156
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d16572 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b34 : v 34 := u7x0 (d16563 v h) b18 (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b69 : ¬ v 69 := u7x0 (d16567 v h) (neg2 b34) b18 (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : ¬ v 79 := u7x0 (d16571 v h) b18 (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b105 : v 105 := u7x2 (d16560 v h) (neg2 b70) b79 b18 b26 (neg2 b3) (neg2 b225)
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b107 : ¬ v 107 := u2x1 h.g56.c7476 (neg2 b105)
  exact u2x2 (d7536 v h) (neg2 b112) b107

theorem d16573 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 70 ∨ v 4 ∨ v 19 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b79 : v 79 := u8x5 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 (neg2 b33) (neg2 b3)
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b80 : ¬ v 80 := u7x1 (d15391 v h) b4 (neg2 b70) b118 (neg2 b79) b26 b154
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d16574 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u6x0 (d16572 v h) (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b69 : ¬ v 69 := u7x0 (d16573 v h) (neg2 b70) b4 b19 b26 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b72 : v 72 := u5x0 (d16303 v h) (neg2 b18) b69 b71 (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b79 : ¬ v 79 := u9x0 (d16562 v h) (neg2 b72) b69 b34 (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b75 : ¬ v 75 := u8x3 (d15611 v h) b77 (neg2 b70) (neg2 b17) b78 b79 (neg2 b33) (neg2 b3)
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  exact u2x2 (d7536 v h) (neg2 b112) b107

theorem d16575 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 79 ∨ v 70 ∨ v 34 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 26 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : v 37 := u5x1 h.g16.c1897 b34 b70 b71 b72
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d16576 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 230 ∨ v 158 ∨ ¬ v 208 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  exact u5x5 h.g40.c5236 b10 b37 b158 (neg2 b208) b230

theorem d16577 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 205 ∨ v 241 ∨ v 169 ∨ v 133 ∨ v 230 ∨ v 158 ∨ ¬ v 208 ∨ ¬ v 72 ∨ ¬ v 79 ∨ ¬ v 27 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b171 : ¬ v 171 := u3x0 h.g27.c3575 (neg2 b72) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b37 : v 37 := u5x1 h.g40.c5236 b10 b158 (neg2 b208) b230
  have b29 : v 29 := u10x8 (d16237 v h) (neg2 b79) b135 b207 b243 b171 b205 b241 b169 b133
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d16578 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 5 ∨ ¬ v 79 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u6x0 (d16572 v h) (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b70 : ¬ v 70 := u6x0 (d16574 v h) (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b72 : v 72 := u8x0 (d16575 v h) (neg2 b79) b70 b34 (neg2 b27) (neg2 b35) b26 b71
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b89 : ¬ v 89 := u4x0 (d16142 v h) (neg2 b101) (neg2 b18) (neg2 b17)
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b276 : ¬ v 276 := u2x1 (d16355 v h) (neg2 b225)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b82 : v 82 := u2x1 h.g23.c3234 (neg2 b119)
  have b155 : ¬ v 155 := u3x0 h.g25.c3471 (neg2 b82) b34
  have b227 : ¬ v 227 := u3x0 h.g31.c3935 (neg2 b82) b34
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b21 : ¬ v 21 := u6x0 (d16576 v h) b230 b158 (neg2 b208) (neg2 b3) (neg2 b225)
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b10 : v 10 := u12x0 (d16577 v h) b205 b241 b169 b133 b230 b158 (neg2 b208) (neg2 b72) (neg2 b79) (neg2 b27) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b40 : v 40 := u5x4 h.g16.c1899 b34 b37 b70 b71
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g6.c522 (neg2 b27) (neg2 b35) (neg2 b40)
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b253 : ¬ v 253 := u3x0 h.g33.c4098 (neg2 b69) b16
  have b148 : ¬ v 148 := u3x1 h.g45.c6437 (neg2 b261) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d16579 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 79 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u6x0 (d16572 v h) (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b70 : ¬ v 70 := u6x0 (d16574 v h) (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b72 : v 72 := u8x0 (d16575 v h) (neg2 b79) b70 b34 (neg2 b27) (neg2 b35) b26 b71
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u8x0 (d16578 v h) b5 (neg2 b79) (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b10 : v 10 := u4x1 (d15559 v h) (neg2 b267) b5 (neg2 b225)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b84 : ¬ v 84 := u5x4 h.g16.c1898 b34 b37 b70 b71
  have b82 : ¬ v 82 := u3x1 h.g25.c3471 (neg2 b155) b34
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  exact u3x3 (d16324 v h) b116 b114 b115

theorem d16580 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 5 ∨ ¬ v 79 ∨ ¬ v 74 ∨ v 217 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g6.c522 (neg2 b27) (neg2 b35) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b253 : ¬ v 253 := u3x0 h.g33.c4098 (neg2 b69) b16
  have b181 : ¬ v 181 := u3x0 h.g27.c3634 (neg2 b69) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d16581 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u6x0 (d16574 v h) (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u6x0 (d16572 v h) (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b89 : ¬ v 89 := u4x0 (d16142 v h) (neg2 b101) (neg2 b18) (neg2 b17)
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b72 : v 72 := u8x0 (d16575 v h) (neg2 b79) b70 b34 (neg2 b27) (neg2 b35) b26 b71
  have b5 : v 5 := u7x0 (d16579 v h) (neg2 b79) (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b40 : ¬ v 40 := u10x0 (d16580 v h) (neg2 b5) (neg2 b79) (neg2 b74) b217 (neg2 b69) (neg2 b27) (neg2 b35) (neg2 b3) (neg2 b225)
  have b37 : v 37 := u5x1 h.g16.c1899 b34 b70 b71 b40
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b171 : ¬ v 171 := u3x0 h.g27.c3575 (neg2 b72) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  exact u10x10 (d16237 v h) (neg2 b79) b135 b207 b243 b171 b205 b241 b169 b29 b133

theorem d16582 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u6x0 (d16572 v h) (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b70 : ¬ v 70 := u6x0 (d16574 v h) (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b79 : ¬ v 79 := u6x0 (d16581 v h) (neg2 b27) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b191 : ¬ v 191 := u3x0 h.g28.c3702 (neg2 b78) b26
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b80 : v 80 := u8x0 (d15472 v h) (neg2 b20) b79 (neg2 b69) b8 b25 (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b83 : ¬ v 83 := u13x0 (d15430 v h) b36 b34 b190 b226 b8 b227 b191 b155 b193 b229 b157 b154
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d16583 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 79 ∨ v 34 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u5x0 (d16582 v h) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b69 : ¬ v 69 := u5x1 (d16308 v h) (neg2 b70) b27 (neg2 b3) (neg2 b225)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b159 : ¬ v 159 := u3x0 (d16545 v h) (neg2 b105) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b72 : ¬ v 72 := u13x0 (d16553 v h) b123 b159 b231 b195 b233 b125 b197 b161 b160 b196 b124 b6
  have b18 : ¬ v 18 := u5x1 (d16303 v h) b72 b69 b71 (neg2 b225)
  exact u6x6 (d16292 v h) b72 b34 b18 b69 b71 (neg2 b225)

theorem d16584 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 10 ∨ v 21 ∨ v 160 ∨ ¬ v 74 ∨ ¬ v 18 ∨ v 159 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b276 : ¬ v 276 := u2x1 (d16355 v h) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u2x0 h.g56.c7523 (neg2 b271)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b275 : v 275 := u3x1 (d16353 v h) b274 (neg2 b225)
  have b7 : v 7 := u5x2 (d12747 v h) b276 b274 (neg2 b261) b270
  have b343 : v 343 := u5x3 h.g52.c7124 (neg2 b79) b341 b342 b344
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b216 : v 216 := u2x1 h.g52.c7108 (neg2 b343)
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d16585 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 155 ∨ v 43 ∨ v 10 ∨ v 21 ∨ v 124 ∨ v 154 ∨ v 123 ∨ v 125 ∨ v 156 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b276 : ¬ v 276 := u2x1 (d16355 v h) (neg2 b225)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b267 : v 267 := u10x4 (d15749 v h) b261 b125 b155 b124 b43 b156 b154 b123 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u2x0 h.g56.c7512 (neg2 b267)
  exact u5x5 (d16494 v h) b21 b10 b266 b265 b276

theorem d16586 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 34 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : ¬ v 27 := u5x0 (d16582 v h) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b288 : ¬ v 288 := u3x0 h.g47.c6653 (neg2 b225) b25
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b276 : ¬ v 276 := u2x1 (d16355 v h) (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b70 : ¬ v 70 := u7x0 (d16583 v h) (neg2 b79) b34 (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b18 : v 18 := u7x1 (d16307 v h) b34 (neg2 b69) b27 b71 (neg2 b3) (neg2 b225)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b72 : ¬ v 72 := u13x0 (d16553 v h) b123 b159 b231 b195 b233 b125 b197 b161 b160 b196 b124 b6
  have b37 : v 37 := u5x1 h.g16.c1897 b34 b70 b71 b72
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b5 : v 5 := u11x0 (d16584 v h) b10 b21 b160 (neg2 b74) (neg2 b18) b159 (neg2 b2) (neg2 b79) b27 (neg2 b225)
  have b43 : ¬ v 43 := u9x0 (d16519 v h) (neg2 b5) b10 (neg2 b37) b72 b160 (neg2 b35) b70 (neg2 b225)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b261 : v 261 := u11x0 (d16585 v h) b155 b43 b10 b21 b124 b154 b123 b125 b156 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b266 : v 266 := u5x2 (d16494 v h) b21 b10 b265 b276
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b270 : ¬ v 270 := u2x0 h.g56.c7523 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b286 : ¬ v 286 := u2x0 h.g47.c6636 b172
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b7 : v 7 := u5x2 (d12747 v h) b276 b274 (neg2 b261) b270
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b28 : v 28 := u12x0 (d9137 v h) b344 b316 b288 b372 b286 b342 b314 b370 (neg2 b204) (neg2 b122) b26
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b44 : v 44 := u5x2 h.g39.c5037 b20 b127 (neg2 b204) b235
  exact u4x4 h.g6.c551 (neg2 b28) (neg2 b29) (neg2 b44) (neg2 b45)

theorem d16587 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 79 ∨ v 27 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b69 : ¬ v 69 := u5x1 (d16308 v h) (neg2 b70) b27 (neg2 b3) (neg2 b225)
  have b80 : v 80 := u5x0 (d16549 v h) b79 (neg2 b70) (neg2 b3) (neg2 b225)
  have b78 : ¬ v 78 := u5x2 h.g14.c1609 b26 b69 b71 (neg2 b80)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b75 : ¬ v 75 := u8x3 (d15611 v h) b77 (neg2 b70) (neg2 b17) b78 b79 (neg2 b33) (neg2 b3)
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  exact u2x2 h.g22.c3143 (neg2 b107) b75

theorem d16588 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 27 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b70 : ¬ v 70 := u6x0 (d16587 v h) b79 b27 b71 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  exact u3x3 h.g22.c3138 (neg2 b106) (neg2 b78) b27

theorem d16589 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b27 : ¬ v 27 := u5x0 (d16582 v h) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b79 : v 79 := u5x0 (d16588 v h) b27 b71 (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b34 : v 34 := u6x1 (d16586 v h) (neg2 b79) (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b69 : ¬ v 69 := u7x0 (d16567 v h) (neg2 b34) b18 (neg2 b35) b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b159 : ¬ v 159 := u3x0 (d16545 v h) (neg2 b105) (neg2 b17)
  have b72 : v 72 := u7x1 (d16535 v h) (neg2 b5) (neg2 b34) (neg2 b35) b69 b71 (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  exact u13x13 (d16553 v h) (neg2 b72) b123 b159 b231 b195 b233 b125 b197 b161 b160 b196 b124 b6

theorem d16590 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 70 ∨ v 115 ∨ v 34 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b14 : v 14 := u5x3 h.g11.c1234 b8 (neg2 b69) (neg2 b70) b80
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  exact u4x4 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d16591 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 84 ∨ v 69 ∨ ¬ v 70 ∨ v 34 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b35 : ¬ v 35 := u4x0 (d16589 v h) b71 (neg2 b3) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b72 : v 72 := u6x0 (d16292 v h) b34 b18 b69 b71 (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b76 : ¬ v 76 := u5x4 h.g12.c1374 b18 b69 b22 b71
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b73 : v 73 := u7x6 (d14814 v h) b76 b6 b35 (neg2 b3) b74 (neg2 b33)
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b75 : ¬ v 75 := u9x4 (d16127 v h) (neg2 b73) b247 b139 b211 b22 b12 b137 b6
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  exact u4x4 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33) (neg2 b37)

theorem d16592 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 19 ∨ v 140 ∨ ¬ v 72 ∨ v 4 ∨ v 147 ∨ v 125 ∨ v 22 ∨ v 12 ∨ v 162 ∨ v 146 ∨ v 119 ∨ v 160 ∨ v 124 ∨ v 120 ∨ v 35 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b140 : ¬ v 140 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b159 : ¬ v 159 := u3x0 (d16545 v h) (neg2 b105) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b163 : ¬ v 163 := u9x0 (d16290 v h) b119 b35 b118 b121 b160 b162 b159 b6
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b361 : ¬ v 361 := u2x0 h.g53.c7258 b148
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b364 : v 364 := u5x4 h.g54.c7290 (neg2 b72) b361 b362 b363
  exact u3x3 h.g54.c7288 (neg2 b364) (neg2 b248) b12

theorem d16593 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 79 ∨ v 34 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b35 : ¬ v 35 := u4x0 (d16589 v h) b71 (neg2 b3) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b69 : ¬ v 69 := u7x0 (d16590 v h) (neg2 b70) b115 b34 b26 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b83 : ¬ v 83 := u7x3 (d12514 v h) b78 (neg2 b3) (neg2 b17) b80 (neg2 b33) b77
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b18 : v 18 := u8x0 (d16591 v h) (neg2 b84) b69 (neg2 b70) b34 b71 (neg2 b3) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b72 : v 72 := u5x0 (d16303 v h) (neg2 b18) b69 b71 (neg2 b225)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b2 : v 2 := u4x3 (d13114 v h) b4 (neg2 b72) b156
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b5 : v 5 := u4x0 (d16295 v h) (neg2 b72) (neg2 b70) (neg2 b225)
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b140 : ¬ v 140 := u8x0 (d11495 v h) b156 b155 b157 b34 b12 b139 b138
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b105 : ¬ v 105 := u17x0 (d16592 v h) b19 b140 (neg2 b72) b4 b147 b125 b22 b12 b162 b146 b119 b160 b124 b120 b35 (neg2 b225)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b73 : ¬ v 73 := u10x0 (d16227 v h) (neg2 b75) b126 b162 b234 b198 b19 b160 b196 b124
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  exact u4x4 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d16594 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 76 ∨ v 73 ∨ ¬ v 84 ∨ v 35 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b38 : v 38 := u5x2 h.g16.c1943 b35 b73 b75 (neg2 b84)
  exact u6x6 (d14798 v h) b6 (neg2 b38) b76 b75 (neg2 b33) b73

theorem d16595 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 10 ∨ ¬ v 84 ∨ v 70 ∨ v 34 ∨ v 35 ∨ v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b37 : v 37 := u5x1 h.g16.c1898 b34 b70 b71 (neg2 b84)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b133 : ¬ v 133 := u2x0 h.g24.c3325 b82
  have b72 : v 72 := u6x0 (d16306 v h) b70 b34 b18 b71 (neg2 b225)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b76 : ¬ v 76 := u5x4 h.g12.c1410 b18 b21 b70 b71
  have b171 : ¬ v 171 := u3x0 h.g27.c3575 (neg2 b72) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b75 : v 75 := u6x0 (d16594 v h) b76 b73 (neg2 b84) b35 (neg2 b225)
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  have b172 : ¬ v 172 := u4x0 h.g27.c3581 b169 b170 b171
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d16596 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 27 ∨ ¬ v 29 ∨ v 72 ∨ ¬ v 18 ∨ v 10 ∨ v 21 ∨ v 162 ∨ v 68 ∨ v 70 ∨ v 35 ∨ v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u2x1 (d16355 v h) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b19 : ¬ v 19 := u3x0 (d16283 v h) b5 (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b266 : v 266 := u5x2 (d16494 v h) b21 b10 b265 b276
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b189 : ¬ v 189 := u3x0 (d16326 v h) b274 b276
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b58 : v 58 := u5x0 h.g20.c2872 b61 b70 b71 b72
  exact u4x4 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57) (neg2 b58)

theorem d16599 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 27 ∨ ¬ v 29 ∨ v 72 ∨ v 70 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  exact u5x5 h.g17.c2222 b42 b45 b70 b71 b72

theorem d16600 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 72 ∨ v 154 ∨ ¬ v 18 ∨ v 10 ∨ v 21 ∨ v 157 ∨ v 81 ∨ v 70 ∨ ¬ v 79 ∨ v 35 ∨ v 26 ∨ v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b5 : v 5 := u13x0 (d16596 v h) (neg2 b27) (neg2 b29) b72 (neg2 b18) b10 b21 b162 b68 b70 b35 b71 (neg2 b225)
  have b43 : ¬ v 43 := u7x0 (d16599 v h) (neg2 b5) (neg2 b27) (neg2 b29) b72 b70 b71
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b96 : ¬ v 96 := u11x1 (d12567 v h) (neg2 b79) b157 (neg2 b18) (neg2 b17) b154 b155 b26 b81 b82 b25
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b222 : v 222 := u4x1 (d16332 v h) b224 b223 (neg2 b225)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  exact u5x5 h.g20.c2872 b58 b61 b70 b71 b72

theorem d16601 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 18 ∨ v 124 ∨ ¬ v 74 ∨ ¬ v 69 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 35 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b5 : v 5 := u5x0 (d16310 v h) b35 (neg2 b79) b27 (neg2 b225)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u7x7 (d16523 v h) b235 b199 b163 b76 (neg2 b69) (neg2 b3) (neg2 b225)

theorem d16602 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 34 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u4x0 (d16589 v h) b71 (neg2 b3) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u2x1 (d16355 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b70 : ¬ v 70 := u6x0 (d16593 v h) (neg2 b79) b34 b71 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b37 : v 37 := u5x1 h.g16.c1898 b34 b70 b71 (neg2 b84)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b18 : v 18 := u8x0 (d16595 v h) b10 (neg2 b84) b70 b34 b35 b71 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b27 : v 27 := u10x0 (d16601 v h) (neg2 b18) b124 (neg2 b74) (neg2 b69) (neg2 b2) (neg2 b79) b35 (neg2 b3) (neg2 b225)
  have b72 : v 72 := u14x1 (d16600 v h) (neg2 b27) b154 (neg2 b18) b10 b21 b157 b81 b70 (neg2 b79) b35 b26 b71 (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b78 : ¬ v 78 := u3x1 h.g25.c3470 (neg2 b155) b26
  have b265 : v 265 := u5x3 (d16494 v h) b21 b10 b266 b276
  have b83 : ¬ v 83 := u7x3 (d12514 v h) b78 (neg2 b3) (neg2 b17) b80 (neg2 b33) b77
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  exact u5x5 h.g24.c3291 (neg2 b127) b123 b124 b125 b126

theorem d16603 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 70 ∨ v 79 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b105 : v 105 := u7x2 (d16560 v h) (neg2 b70) b79 b18 b26 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : ¬ v 107 := u2x1 h.g56.c7476 (neg2 b105)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d16604 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 70 ∨ v 34 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b35 : ¬ v 35 := u4x0 (d16589 v h) b71 (neg2 b3) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b115 : v 115 := u7x2 (d16590 v h) (neg2 b69) (neg2 b70) b34 b26 (neg2 b3) (neg2 b225)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g22.c3147 (neg2 b107) (neg2 b83) b35

theorem d16605 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 34 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : ¬ v 79 := u5x0 (d16602 v h) b34 b71 (neg2 b3) (neg2 b225)
  have b35 : ¬ v 35 := u4x0 (d16589 v h) b71 (neg2 b3) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b80 : v 80 := u5x0 (d16549 v h) b79 (neg2 b70) (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b69 : ¬ v 69 := u6x0 (d16604 v h) (neg2 b70) b34 b71 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u5x2 h.g14.c1609 b26 b69 b71 (neg2 b80)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b115 : ¬ v 115 := u4x0 (d12617 v h) b110 b35 b25
  exact u3x3 (d16324 v h) b116 b114 b115

theorem d16606 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 60 ∨ ¬ v 57 ∨ ¬ v 95 ∨ v 36 ∨ v 79 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b40 : v 40 := u5x4 h.g17.c2025 b36 b77 b38 b79
  have b64 : v 64 := u5x4 h.g21.c3003 b60 b77 b62 (neg2 b95)
  exact u4x4 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57) (neg2 b64)

theorem d16607 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d16602 v h) b34 b71 (neg2 b3) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b70 : ¬ v 70 := u5x0 (d16605 v h) b34 b71 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b80 : v 80 := u8x0 (d15472 v h) (neg2 b20) b79 (neg2 b69) b8 b25 (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b223 : v 223 := u4x2 (d16332 v h) b224 b222 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b12 : ¬ v 12 := u8x0 (d16606 v h) b60 (neg2 b57) (neg2 b95) b36 b79 (neg2 b3) (neg2 b225)
  have b72 : ¬ v 72 := u5x4 h.g11.c1238 b8 (neg2 b69) b12 b79
  have b16 : v 16 := u5x4 h.g11.c1239 b8 (neg2 b69) b12 b79
  have b18 : v 18 := u6x3 (d16306 v h) b72 b70 b34 b71 (neg2 b225)
  have b37 : v 37 := u5x1 h.g16.c1897 b34 b70 b71 b72
  have b64 : ¬ v 64 := u4x3 h.g4.c343 (neg2 b3) (neg2 b16) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g8.c676 (neg2 b33) (neg2 b37) (neg2 b57)
  exact u5x5 h.g20.c2874 b58 b61 b70 b71 b64

theorem d16612 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 80 ∨ v 78 ∨ ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  exact u4x4 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d16613 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 78 ∨ ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u6x0 (d16612 v h) b80 b78 (neg2 b70) (neg2 b3) (neg2 b225)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  have b8 : v 8 := u5x0 h.g11.c1198 b77 b78 b14 b80
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  exact u4x4 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d16614 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b34 : v 34 := u4x0 (d16607 v h) b71 (neg2 b3) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b79 : v 79 := u6x2 (d16603 v h) b18 (neg2 b70) b26 (neg2 b3) (neg2 b225)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b80 : v 80 := u5x0 (d16613 v h) b78 (neg2 b70) (neg2 b3) (neg2 b225)
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b57 : v 57 := u5x1 (d14899 v h) (neg2 b79) (neg2 b80) b25 (neg2 b225)
  have b222 : v 222 := u4x1 (d16332 v h) b224 b223 (neg2 b225)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  exact u3x3 (d12738 v h) b58 b101 (neg2 b94)

theorem d16615 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 28 ∨ v 203 ∨ v 167 ∨ v 200 ∨ v 164 ∨ ¬ v 79 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b168 : ¬ v 168 := u6x1 (d15354 v h) b28 b167 (neg2 b78) (neg2 b79) b164
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b204 : v 204 := u4x1 (d8021 v h) b168 b25 (neg2 b225)
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d16616 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 36 ∨ v 8 ∨ v 80 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  exact u4x4 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d16617 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b35 : ¬ v 35 := u4x0 (d16589 v h) b71 (neg2 b3) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b34 : v 34 := u4x0 (d16607 v h) b71 (neg2 b3) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b70 : ¬ v 70 := u4x0 (d16614 v h) b71 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b80 : ¬ v 80 := u7x6 (d14913 v h) (neg2 b79) b155 b119 b154 b118 b26
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b76 : ¬ v 76 := u14x0 (d16218 v h) b118 b190 b226 b154 b228 b192 b156 b120 b155 b227 b191 b119 b18
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b75 : v 75 := u6x0 (d16594 v h) b76 b73 (neg2 b84) b35 (neg2 b225)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b164 : ¬ v 164 := u3x0 h.g26.c3526 (neg2 b69) b8
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b78 : v 78 := u7x0 (d16616 v h) b36 b8 b80 (neg2 b69) (neg2 b3) (neg2 b225)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b28 : v 28 := u8x1 (d16615 v h) (neg2 b78) b203 b167 b200 b164 (neg2 b79) (neg2 b225)
  have b19 : ¬ v 19 := u4x0 h.g4.c378 (neg2 b20) (neg2 b27) (neg2 b28)
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b28) (neg2 b29)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b72 : v 72 := u5x4 h.g12.c1409 b18 b21 b70 b71
  exact u13x13 (d16553 v h) (neg2 b72) b123 b159 b231 b195 b233 b125 b197 b161 b160 b196 b124 b6

theorem d16618 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16554 v h) b71 (neg2 b3) (neg2 b225)
  have b35 : ¬ v 35 := u4x0 (d16589 v h) b71 (neg2 b3) (neg2 b225)
  have b34 : v 34 := u4x0 (d16607 v h) b71 (neg2 b3) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b70 : ¬ v 70 := u4x0 (d16614 v h) b71 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b79 : ¬ v 79 := u4x0 (d16617 v h) b71 (neg2 b3) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b20 : v 20 := u5x2 (d15233 v h) (neg2 b74) b109 b111 b18
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b80 : v 80 := u8x0 (d15472 v h) (neg2 b20) b79 (neg2 b69) b8 b25 (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b223 : v 223 := u4x2 (d16332 v h) b224 b222 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b120 : ¬ v 120 := u3x0 h.g23.c3249 (neg2 b95) b58
  have b156 : ¬ v 156 := u3x0 h.g25.c3481 (neg2 b95) b58
  exact u8x8 (d12277 v h) (neg2 b80) b120 b156 b119 b155 b154 b26 b118

theorem d16620 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 10 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u3x0 (d16618 v h) (neg2 b3) (neg2 b225)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b28 : ¬ v 28 := u4x2 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b29)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b200 : ¬ v 200 := u3x0 h.g29.c3759 (neg2 b73) b20
  have b164 : ¬ v 164 := u3x0 h.g26.c3527 (neg2 b73) b20
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  exact u8x8 (d16615 v h) (neg2 b78) b28 b203 b167 b200 b164 (neg2 b79) (neg2 b225)

theorem d16621 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 223 ∨ ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u3x0 (d16618 v h) (neg2 b3) (neg2 b225)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u5x0 (d16613 v h) b78 (neg2 b70) (neg2 b3) (neg2 b225)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b58 : ¬ v 58 := u6x2 (d14918 v h) (neg2 b111) b106 (neg2 b80) b25 (neg2 b225)
  have b222 : v 222 := u4x1 (d16332 v h) b224 b223 (neg2 b225)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  exact u2x2 h.g30.c3897 (neg2 b222) b94

theorem d16622 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b71 : v 71 := u3x0 (d16618 v h) (neg2 b3) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b78 : v 78 := u5x0 (d16621 v h) b223 (neg2 b70) (neg2 b3) (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b10 : ¬ v 10 := u6x1 (d16620 v h) (neg2 b78) (neg2 b79) (neg2 b70) (neg2 b3) (neg2 b225)
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b224 : v 224 := u4x0 (d16332 v h) b222 b223 (neg2 b225)
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b76 : v 76 := u5x4 h.g11.c1177 b6 b10 (neg2 b70) (neg2 b71)
  have b170 : ¬ v 170 := u3x0 h.g26.c3567 (neg2 b71) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b21 : v 21 := u8x6 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 (neg2 b70)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b61 : ¬ v 61 := u4x3 h.g5.c480 (neg2 b17) (neg2 b21) (neg2 b57)
  have b135 : ¬ v 135 := u3x0 h.g24.c3348 (neg2 b96) b61
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  exact u9x9 (d10768 v h) (neg2 b84) b206 b170 b242 b241 b205 b169 b136 b37

theorem d16623 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 60 ∨ ¬ v 57 ∨ ¬ v 95 ∨ v 20 ∨ v 79 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b24 : v 24 := u5x4 h.g13.c1456 b20 b77 b22 b79
  have b64 : v 64 := u5x4 h.g21.c3003 b60 b77 b62 (neg2 b95)
  exact u4x4 h.g5.c483 (neg2 b17) (neg2 b24) (neg2 b57) (neg2 b64)

theorem d16624 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u3x0 (d16618 v h) (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : ¬ v 79 := u4x0 (d16622 v h) (neg2 b70) (neg2 b3) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u5x0 (d16549 v h) b79 (neg2 b70) (neg2 b3) (neg2 b225)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b223 : v 223 := u4x2 (d16332 v h) b224 b222 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b38 : ¬ v 38 := u7x0 (d16623 v h) b60 (neg2 b57) (neg2 b95) b20 b79 (neg2 b225)
  have b40 : v 40 := u5x4 h.g17.c2025 b36 b77 b38 b79
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b22 : v 22 := u5x2 h.g13.c1456 b20 b77 b79 b24
  have b62 : v 62 := u5x2 h.g21.c3000 b60 b77 b79 b64
  exact u4x4 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57) (neg2 b62)

theorem d16626 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 57 ∨ v 80 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u3x0 (d16618 v h) (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b70 : ¬ v 70 := u3x0 (d16624 v h) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b111 : v 111 := u5x3 (d15233 v h) (neg2 b74) b109 b20 b18
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b8 : v 8 := u3x2 h.g22.c3178 (neg2 b111) (neg2 b71)
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b38 : v 38 := u5x2 h.g17.c2029 b36 b77 b39 b80
  have b62 : v 62 := u5x2 h.g21.c3004 b60 b77 b63 b80
  exact u4x4 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57) (neg2 b62)

theorem d16627 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 18 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b70 : ¬ v 70 := u3x0 (d16624 v h) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b71 : v 71 := u3x0 (d16618 v h) (neg2 b3) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b224 : v 224 := u4x0 (d16332 v h) b222 b223 (neg2 b225)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b20 : v 20 := u6x0 (d16626 v h) (neg2 b57) b80 b18 (neg2 b3) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b12 : v 12 := u5x2 h.g11.c1240 b8 (neg2 b69) (neg2 b71) b80
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b39 : v 39 := u5x3 h.g17.c2029 b36 b77 b38 b80
  have b63 : v 63 := u5x3 h.g21.c3004 b60 b77 b62 b80
  exact u4x4 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57) (neg2 b63)

theorem d16628 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 78 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b70 : ¬ v 70 := u3x0 (d16624 v h) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u3x0 (d16618 v h) (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b41 : ¬ v 41 := u7x0 (d15478 v h) b80 b78 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b49 : ¬ v 49 := u7x0 (d15564 v h) b77 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  exact u4x4 (d8045 v h) (neg2 b225) b25 b41 b49

theorem d16629 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u3x0 (d16618 v h) (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b70 : ¬ v 70 := u3x0 (d16624 v h) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b78 : ¬ v 78 := u5x0 (d16627 v h) b18 (neg2 b79) (neg2 b3) (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b80 : v 80 := u4x0 (d16628 v h) b78 (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b57 : v 57 := u5x1 (d14899 v h) (neg2 b79) (neg2 b80) b25 (neg2 b225)
  have b114 : v 114 := u3x1 (d16324 v h) b116 b115
  have b76 : v 76 := u6x2 (d14788 v h) b6 (neg2 b57) b75 (neg2 b33) b73
  have b35 : v 35 := u5x1 (d11283 v h) (neg2 b114) (neg2 b74) b105 (neg2 b33)
  have b19 : v 19 := u12x10 (d15215 v h) (neg2 b76) b20 (neg2 b74) b233 b125 b197 b161 b123 b195 b231 b159
  exact u4x4 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d16630 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 57 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u3x0 (d16618 v h) (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b70 : ¬ v 70 := u3x0 (d16624 v h) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b110 : v 110 := u5x3 (d12033 v h) b8 (neg2 b69) b112 (neg2 b71)
  have b12 : v 12 := u5x2 h.g11.c1240 b8 (neg2 b69) (neg2 b71) b80
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b39 : v 39 := u5x3 h.g17.c2029 b36 b77 b38 b80
  have b63 : v 63 := u5x3 h.g21.c3004 b60 b77 b62 b80
  exact u4x4 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57) (neg2 b63)

theorem d16631 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u4x0 (d16629 v h) (neg2 b79) (neg2 b3) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u3x0 (d16618 v h) (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b70 : ¬ v 70 := u3x0 (d16624 v h) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b224 : v 224 := u4x0 (d16332 v h) b222 b223 (neg2 b225)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b8 : v 8 := u5x0 (d16630 v h) (neg2 b57) b80 (neg2 b3) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  have b37 : v 37 := u5x1 h.g16.c1904 b34 b70 b39 (neg2 b84)
  have b61 : v 61 := u5x1 h.g20.c2879 b58 b70 b63 (neg2 b96)
  exact u4x4 h.g8.c676 (neg2 b33) (neg2 b37) (neg2 b57) (neg2 b61)

theorem d16632 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u3x0 (d16618 v h) (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b70 : ¬ v 70 := u3x0 (d16624 v h) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b78 : ¬ v 78 := u4x0 (d16631 v h) (neg2 b79) (neg2 b3) (neg2 b225)
  have b80 : v 80 := u4x0 (d16628 v h) b78 (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b57 : v 57 := u5x1 (d14899 v h) (neg2 b79) (neg2 b80) b25 (neg2 b225)
  have b114 : v 114 := u3x1 (d16324 v h) b116 b115
  have b222 : v 222 := u4x1 (d16332 v h) b224 b223 (neg2 b225)
  have b35 : v 35 := u5x1 (d11283 v h) (neg2 b114) (neg2 b74) b105 (neg2 b33)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  exact u3x3 h.g22.c3142 (neg2 b106) (neg2 b94) b59

theorem d16633 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b71 : v 71 := u3x0 (d16618 v h) (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b70 : ¬ v 70 := u3x0 (d16624 v h) (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b79 : ¬ v 79 := u3x0 (d16632 v h) (neg2 b3) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b80 : v 80 := u8x0 (d15472 v h) (neg2 b20) b79 (neg2 b69) b8 b25 (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b223 : v 223 := u4x2 (d16332 v h) b224 b222 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b12 : ¬ v 12 := u8x0 (d16606 v h) b60 (neg2 b57) (neg2 b95) b36 b79 (neg2 b3) (neg2 b225)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b76 : v 76 := u5x4 h.g11.c1159 b6 (neg2 b69) b12 (neg2 b71)
  have b16 : v 16 := u5x4 h.g11.c1161 b6 (neg2 b69) b12 (neg2 b71)
  have b137 : ¬ v 137 := u3x0 h.g24.c3352 (neg2 b69) b12
  have b22 : v 22 := u8x0 (d12046 v h) b209 b245 (neg2 b76) b6 b12 (neg2 b71) b137
  have b40 : ¬ v 40 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  exact u5x5 h.g17.c2025 b36 b77 b38 b79 b40

theorem d16634 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 79 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : ¬ v 3 := u2x0 (d16633 v h) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b224 : v 224 := u4x0 (d16332 v h) b222 b223 (neg2 b225)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u5x1 (d16303 v h) b72 b69 b71 (neg2 b225)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b34 : v 34 := u6x1 (d16292 v h) b72 b18 b69 b71 (neg2 b225)
  have b62 : ¬ v 62 := u4x3 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  exact u5x5 h.g20.c2836 b58 b69 b62 b71 b72

theorem d16635 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 57 ∨ ¬ v 96 ∨ ¬ v 84 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b58 : v 58 := u3x2 h.g26.c3489 (neg2 b157) (neg2 b96)
  exact u4x4 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57) (neg2 b58)

theorem d16636 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 154 ∨ v 157 ∨ ¬ v 71 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d16637 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 4 ∨ ¬ v 79 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : ¬ v 3 := u2x0 (d16633 v h) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b71 : v 71 := u3x0 (d16634 v h) (neg2 b79) (neg2 b225)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d16638 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 79 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b71 : v 71 := u3x0 (d16634 v h) (neg2 b79) (neg2 b225)
  have b3 : ¬ v 3 := u2x0 (d16633 v h) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b224 : v 224 := u4x0 (d16332 v h) b222 b223 (neg2 b225)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u6x3 (d15206 v h) (neg2 b71) b77 b78 b3 (neg2 b225)
  have b23 : ¬ v 23 := u8x0 (d14845 v h) (neg2 b57) (neg2 b33) (neg2 b96) (neg2 b84) b78 b77 (neg2 b17)
  exact u5x5 h.g13.c1442 b20 b77 b78 b23 b80

theorem d16639 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b3 : ¬ v 3 := u2x0 (d16633 v h) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b71 : v 71 := u3x0 (d16634 v h) (neg2 b79) (neg2 b225)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b78 : v 78 := u3x0 (d16638 v h) (neg2 b79) (neg2 b225)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b4 : ¬ v 4 := u4x1 (d16637 v h) (neg2 b78) (neg2 b79) (neg2 b225)
  have b28 : ¬ v 28 := u4x2 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b29)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b12 : v 12 := u5x4 (d11164 v h) (neg2 b225) b334 (neg2 b71) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b30 : ¬ v 30 := u4x3 h.g3.c247 (neg2 b10) (neg2 b12) (neg2 b29)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b343 : ¬ v 343 := u3x0 h.g52.c7114 (neg2 b212) b30
  have b271 : ¬ v 271 := u3x0 h.g46.c6517 (neg2 b212) b30
  have b342 : v 342 := u5x2 h.g52.c7124 (neg2 b79) b341 b343 b344
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : ¬ v 168 := u3x1 h.g52.c7104 (neg2 b342) b28
  exact u2x2 h.g45.c6504 (neg2 b270) b168

theorem d16640 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 80 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b79 : ¬ v 79 := u2x0 (d16639 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b41 : ¬ v 41 := u6x0 (d15645 v h) b80 (neg2 b17) (neg2 b33) b79 b77
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  have b36 : v 36 := u5x0 h.g17.c2023 b77 b38 b79 b80
  have b52 : v 52 := u5x0 h.g20.c2673 b77 b54 b79 b80
  exact u4x4 h.g7.c647 (neg2 b33) (neg2 b36) (neg2 b49) (neg2 b52)

theorem d16641 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b79 : ¬ v 79 := u2x0 (d16639 v h) (neg2 b225)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b41 : ¬ v 41 := u6x0 (d15645 v h) b80 (neg2 b17) (neg2 b33) b79 b77
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b22 : ¬ v 22 := u3x0 (d16640 v h) b80 (neg2 b225)
  have b20 : v 20 := u5x0 h.g13.c1454 b77 b22 b79 b80
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b54 : v 54 := u5x2 h.g20.c2673 b52 b77 b79 b80
  exact u4x4 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49) (neg2 b54)

theorem d16642 (v : Nat → Prop) (h : Inputs v) : v 110 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : ¬ v 110 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b3 : ¬ v 3 := u2x0 (d16633 v h) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b80 : v 80 := u2x0 (d16641 v h) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b223 : v 223 := u4x2 (d16332 v h) b224 b222 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b79 : ¬ v 79 := u2x0 (d16639 v h) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  exact u3x3 h.g22.c3150 (neg2 b107) (neg2 b95) b59

theorem d16643 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 18 ∨ v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : ¬ v 3 := u2x0 (d16633 v h) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b80 : v 80 := u2x0 (d16641 v h) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : ¬ v 67 := u3x0 (d16320 v h) b116 b114
  have b110 : v 110 := u2x0 (d16642 v h) (neg2 b225)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b72 : v 72 := u6x0 (d16292 v h) b34 b18 b69 b71 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b10 : v 10 := u4x1 (d16445 v h) (neg2 b72) b3 (neg2 b70)
  have b5 : v 5 := u4x0 (d16295 v h) (neg2 b72) (neg2 b70) (neg2 b225)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b2 : v 2 := u4x3 (d13114 v h) b4 (neg2 b72) b156
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b31 : v 31 := u5x3 h.g14.c1696 b27 b73 (neg2 b78) (neg2 b80)
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  exact u4x4 h.g3.c248 (neg2 b10) (neg2 b14) (neg2 b29) (neg2 b31)

theorem d16644 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 18 ∨ v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : ¬ v 3 := u2x0 (d16633 v h) (neg2 b225)
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b80 : v 80 := u2x0 (d16641 v h) (neg2 b225)
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b223 : v 223 := u4x2 (d16332 v h) b224 b222 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b34 : v 34 := u4x0 (d16643 v h) b18 b71 (neg2 b225)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b156 : ¬ v 156 := u3x0 h.g25.c3481 (neg2 b95) b58
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b110 : v 110 := u2x0 (d16642 v h) (neg2 b225)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b199 : ¬ v 199 := u3x1 h.g48.c6813 (neg2 b307) b6
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b127 : v 127 := u5x1 h.g35.c4458 b18 (neg2 b158) b199 b58
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b72 : v 72 := u7x0 (d15161 v h) b71 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b2 : v 2 := u4x3 (d13114 v h) b4 (neg2 b72) b156
  have b43 : ¬ v 43 := u15x0 (d14870 v h) (neg2 b41) b198 b160 b124 b196 b234 b162 b106 b126 (neg2 b57) (neg2 b33) (neg2 b95) (neg2 b83) (neg2 b17)
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b105 : v 105 := u5x4 (d15613 v h) (neg2 b115) b25 b27 b35
  exact u3x3 h.g22.c3132 (neg2 b105) (neg2 b85) b43

theorem d16645 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : ¬ v 3 := u2x0 (d16633 v h) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b80 : v 80 := u2x0 (d16641 v h) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : ¬ v 67 := u3x0 (d16320 v h) b116 b114
  have b110 : v 110 := u2x0 (d16642 v h) (neg2 b225)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b223 : v 223 := u4x2 (d16332 v h) b224 b222 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b34 : v 34 := u4x0 (d16643 v h) b18 b71 (neg2 b225)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b4 : v 4 := u4x0 (d16644 v h) b18 b71 (neg2 b225)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b72 : ¬ v 72 := u4x0 (d16445 v h) b10 b3 (neg2 b70)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b62 : v 62 := u5x2 h.g20.c2836 b58 b69 b71 b72
  exact u4x4 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57) (neg2 b62)

theorem d16646 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b3 : ¬ v 3 := u2x0 (d16633 v h) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b80 : v 80 := u2x0 (d16641 v h) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : ¬ v 67 := u3x0 (d16320 v h) b116 b114
  have b110 : v 110 := u2x0 (d16642 v h) (neg2 b225)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b223 : v 223 := u4x2 (d16332 v h) b224 b222 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u3x0 (d16645 v h) b71 (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b72 : v 72 := u5x0 (d16303 v h) (neg2 b18) b69 b71 (neg2 b225)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b10 : v 10 := u4x1 (d16445 v h) (neg2 b72) b3 (neg2 b70)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b120 : ¬ v 120 := u3x0 h.g23.c3249 (neg2 b95) b58
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b363 : v 363 := u5x3 h.g54.c7290 (neg2 b72) b361 b362 b364
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b194 : ¬ v 194 := u3x1 h.g54.c7276 (neg2 b363) b4
  have b81 : ¬ v 81 := u3x1 h.g25.c3463 (neg2 b154) b34
  have b93 : ¬ v 93 := u3x1 h.g25.c3465 (neg2 b154) b58
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b43 : ¬ v 43 := u15x0 (d14870 v h) (neg2 b41) b198 b160 b124 b196 b234 b162 b106 b126 (neg2 b57) (neg2 b33) (neg2 b95) (neg2 b83) (neg2 b17)
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d16647 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected z)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b3 : ¬ v 3 := u2x0 (d16633 v h) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b80 : v 80 := u2x0 (d16641 v h) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d16324 v h) b116 b114
  have b71 : v 71 := u2x0 (d16646 v h) (neg2 b225)
  exact u3x3 h.g23.c3211 (neg2 b115) (neg2 b71) b3

theorem d16648 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 78 ∨ ¬ v 25 ∨ ¬ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d16650 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 59 ∨ v 6 ∨ v 74 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  exact u4x4 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57) (neg2 b63)

theorem d16651 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 25 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : ¬ v 106 := u5x0 (d16648 v h) (neg2 b78) (neg2 b25) (neg2 b70) (neg2 b3)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b76 : v 76 := u7x0 (d16650 v h) b59 b6 b74 (neg2 b57) b73 (neg2 b3)
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b114 : v 114 := u4x3 (d16376 v h) (neg2 b76) (neg2 b75) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b186 : ¬ v 186 := u3x0 h.g28.c3670 (neg2 b82) b33
  have b150 : ¬ v 150 := u3x0 h.g25.c3438 (neg2 b82) b33
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b189 : ¬ v 189 := u4x0 (d16337 v h) b188 b186 b187
  have b153 : ¬ v 153 := u4x0 (d16319 v h) b152 b150 b151
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b154 : v 154 := u6x1 (d12146 v h) b18 (neg2 b158) (neg2 b76) b155 (neg2 b75)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  exact u2x2 (d7946 v h) (neg2 b154) b2

theorem d16652 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 75 ∨ v 59 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  exact u4x4 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57) (neg2 b62)

theorem d16653 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 38 ∨ ¬ v 163 ∨ v 30 ∨ v 162 ∨ v 230 ∨ v 194 ∨ v 158 ∨ ¬ v 21 ∨ ¬ v 74 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b22 : v 22 := u5x2 (d14985 v h) b30 (neg2 b79) (neg2 b77) b27
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b37 : ¬ v 37 := u4x2 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b38)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b10 : v 10 := u5x0 h.g40.c5233 b37 b158 b194 b230
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b19) (neg2 b21)

theorem d16654 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 34 ∨ ¬ v 26 ∨ ¬ v 6 ∨ v 80 ∨ v 78 ∨ ¬ v 25 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b76 : v 76 := u8x0 (d16652 v h) b75 b59 b27 (neg2 b25) (neg2 b57) b73 (neg2 b79)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b120 : v 120 := u14x8 (d16218 v h) (neg2 b76) b118 b190 b226 b154 b228 b192 b156 b155 b227 b191 b119 b18
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b95 : ¬ v 95 := u3x1 h.g23.c3249 (neg2 b120) b58
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b62 : v 62 := u5x2 h.g21.c2918 b59 b73 b75 (neg2 b96)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b77 : ¬ v 77 := u13x0 (d16653 v h) (neg2 b38) (neg2 b163) b30 b162 b230 b194 b158 (neg2 b21) (neg2 b74) b27 (neg2 b6) (neg2 b79)
  have b32 : v 32 := u5x4 h.g15.c1703 b27 b73 b30 (neg2 b79)
  have b36 : v 36 := u5x0 h.g16.c2008 b77 b78 (neg2 b83) b80
  have b64 : ¬ v 64 := u4x3 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57)
  have b60 : ¬ v 60 := u4x2 h.g8.c692 (neg2 b36) (neg2 b38) (neg2 b62)
  have b63 : v 63 := u5x3 h.g21.c2988 b60 b77 b78 b64
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b39 : ¬ v 39 := u4x1 h.g8.c698 (neg2 b38) (neg2 b62) (neg2 b63)
  exact u5x5 h.g43.c5883 b14 b39 b158 b194 b230

theorem d16655 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 26 ∨ ¬ v 6 ∨ v 80 ∨ v 78 ∨ ¬ v 25 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b115 : ¬ v 115 := u13x0 (d16654 v h) b34 (neg2 b26) (neg2 b6) b80 b78 (neg2 b25) (neg2 b57) b18 b17 (neg2 b79) (neg2 b3) b118
  have b76 : ¬ v 76 := u4x0 (d16438 v h) b115 b17 (neg2 b74)
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b75 : v 75 := u8x1 (d16652 v h) b76 b59 b27 (neg2 b25) (neg2 b57) b73 (neg2 b79)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b95 : ¬ v 95 := u5x3 h.g21.c2920 b59 b73 b62 b76
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b122 : v 122 := u5x1 h.g41.c5506 b12 b158 b194 b62
  have b121 : ¬ v 121 := u3x0 h.g23.c3257 (neg2 b96) b58
  exact u5x5 h.g23.c3258 (neg2 b122) b118 b119 b120 b121

theorem d16656 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 59 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 57 ∨ v 17 ∨ ¬ v 79 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b76 : v 76 := u8x0 (d16652 v h) b75 b59 b27 (neg2 b25) (neg2 b57) b73 (neg2 b79)
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b153 : ¬ v 153 := u4x0 (d16319 v h) b152 b150 b151
  have b189 : ¬ v 189 := u4x0 (d16337 v h) b188 b186 b187
  have b30 : ¬ v 30 := u7x0 (d9148 v h) b189 (neg2 b34) b225 b153 (neg2 b26) (neg2 b2)
  have b32 : v 32 := u5x4 h.g15.c1703 b27 b73 b30 (neg2 b79)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d16657 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 6 ∨ v 80 ∨ v 78 ∨ ¬ v 25 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b34 : v 34 := u12x0 (d16655 v h) (neg2 b26) (neg2 b6) b80 b78 (neg2 b25) (neg2 b57) b18 b17 (neg2 b79) (neg2 b3) b118
  have b115 : ¬ v 115 := u11x0 (d16656 v h) (neg2 b34) (neg2 b26) (neg2 b2) b59 b27 (neg2 b25) (neg2 b57) b17 (neg2 b79) b33
  have b76 : ¬ v 76 := u4x0 (d16438 v h) b115 b17 (neg2 b74)
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b75 : v 75 := u8x1 (d16652 v h) b76 b59 b27 (neg2 b25) (neg2 b57) b73 (neg2 b79)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b153 : ¬ v 153 := u4x0 (d16319 v h) b152 b150 b151
  have b189 : ¬ v 189 := u4x0 (d16337 v h) b188 b186 b187
  exact u7x7 (d9148 v h) (neg2 b30) b189 (neg2 b34) b225 b153 (neg2 b26) (neg2 b2)

theorem d16658 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ ¬ v 101 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b4 : v 4 := u3x2 h.g25.c3460 (neg2 b154) (neg2 b69)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b42 : v 42 := u3x2 h.g22.c3099 (neg2 b101) (neg2 b85)
  exact u4x4 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41) (neg2 b42)

theorem d16659 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 154 ∨ v 156 ∨ v 120 ∨ v 155 ∨ v 119 ∨ v 18 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d16660 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 10 ∨ v 60 ∨ v 28 ∨ v 14 ∨ v 12 ∨ v 26 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b144 : ¬ v 144 := u3x1 h.g45.c6436 (neg2 b261) b14
  have b136 : ¬ v 136 := u3x1 h.g45.c6434 (neg2 b261) b10
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b341 : ¬ v 341 := u3x0 h.g52.c7094 (neg2 b122) b26
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b382 : v 382 := u10x3 (d9191 v h) b60 b298 b354 b326 b299 b327 b383 b355 (neg2 b204)
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  have b58 : v 58 := u3x2 h.g55.c7434 (neg2 b382) (neg2 b122)
  have b127 : ¬ v 127 := u4x1 (d10789 v h) (neg2 b382) (neg2 b6) (neg2 b3)
  have b235 : ¬ v 235 := u3x1 h.g52.c7119 (neg2 b344) b27
  exact u7x7 (d7605 v h) b199 b235 b127 b17 (neg2 b58) b18 (neg2 b57)

theorem d16661 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u9x0 (d16651 v h) (neg2 b25) (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) (neg2 b3) b33
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b26 : ¬ v 26 := u11x0 (d16657 v h) (neg2 b6) b80 b78 (neg2 b25) (neg2 b57) b18 b17 (neg2 b79) (neg2 b3) b33
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b76 : ¬ v 76 := u8x0 (d16659 v h) b154 b156 b120 b155 b119 b18 b118
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b75 : v 75 := u8x1 (d16652 v h) b76 b59 b27 (neg2 b25) (neg2 b57) b73 (neg2 b79)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b8 : v 8 := u5x0 h.g11.c1234 (neg2 b69) (neg2 b70) b14 b80
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b10 : ¬ v 10 := u4x1 h.g2.c215 (neg2 b8) (neg2 b20) (neg2 b21)
  have b261 : ¬ v 261 := u14x0 (d16660 v h) b10 b60 b28 b14 b12 b26 b27 (neg2 b6) (neg2 b57) b18 b17 (neg2 b79) (neg2 b3)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b47 : ¬ v 47 := u4x1 h.g8.c734 (neg2 b41) (neg2 b57) (neg2 b63)
  exact u5x5 h.g18.c2274 b43 b73 b46 b47 (neg2 b88)

theorem d16662 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 153 ∨ v 189 ∨ ¬ v 34 ∨ ¬ v 76 ∨ v 120 ∨ v 156 ∨ ¬ v 27 ∨ ¬ v 25 ∨ v 18 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b154 : v 154 := u8x1 (d16659 v h) (neg2 b76) b156 b120 b155 b119 b18 b118
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  exact u2x2 (d7946 v h) (neg2 b154) b2

theorem d16665 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 2 ∨ ¬ v 4 ∨ v 153 ∨ v 189 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d16666 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 2 ∨ ¬ v 4 ∨ v 153 ∨ v 189 ∨ ¬ v 34 ∨ ¬ v 57 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b64 : ¬ v 64 := u4x3 h.g4.c343 (neg2 b3) (neg2 b16) (neg2 b57)
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  exact u5x5 h.g44.c6129 b15 b40 b153 b189 b64

theorem d16667 (v : Nat → Prop) (h : Inputs v) : v 155 ∨ v 154 ∨ v 153 ∨ v 189 ∨ ¬ v 34 ∨ ¬ v 76 ∨ v 6 ∨ ¬ v 57 ∨ v 18 ∨ v 73 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : ¬ v 155 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b119 : v 119 := u8x5 (d16659 v h) (neg2 b76) b154 b156 b120 b155 b18 b118
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b4 : v 4 := u3x2 h.g23.c3236 (neg2 b119) (neg2 b70)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b14 : ¬ v 14 := u6x0 (d16665 v h) (neg2 b2) (neg2 b4) b153 b189 (neg2 b34)
  have b16 : ¬ v 16 := u8x0 (d16666 v h) (neg2 b2) (neg2 b4) b153 b189 (neg2 b34) (neg2 b57) (neg2 b3)
  exact u5x5 h.g10.c1119 b6 b73 b74 b14 b16

theorem d16668 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 114 ∨ v 101 ∨ ¬ v 70 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : v 41 := u3x2 h.g23.c3206 (neg2 b114) (neg2 b86)
  exact u4x4 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41) (neg2 b42)

theorem d16669 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 43 ∨ v 59 ∨ v 6 ∨ v 18 ∨ v 265 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b194 : v 194 := u5x3 h.g37.c4711 b6 b122 b43 b59
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u4x4 (d15659 v h) b18 (neg2 b194) (neg2 b158) b265

theorem d16670 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 25 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b76 : v 76 := u7x0 (d16650 v h) b59 b6 b74 (neg2 b57) b73 (neg2 b3)
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b114 : v 114 := u4x3 (d16376 v h) (neg2 b76) (neg2 b75) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b186 : ¬ v 186 := u3x0 h.g28.c3670 (neg2 b82) b33
  have b150 : ¬ v 150 := u3x0 h.g25.c3438 (neg2 b82) b33
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b189 : ¬ v 189 := u4x0 (d16337 v h) b188 b186 b187
  have b153 : ¬ v 153 := u4x0 (d16319 v h) b152 b150 b151
  have b155 : ¬ v 155 := u5x0 (d16668 v h) (neg2 b114) b101 (neg2 b70) (neg2 b3)
  have b154 : v 154 := u13x1 (d16667 v h) b155 b153 b189 (neg2 b34) (neg2 b76) b6 (neg2 b57) b18 b73 (neg2 b70) (neg2 b3) b118
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b122 : v 122 := u6x0 (d16669 v h) b43 b59 b6 b18 b265
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b4 : v 4 := u3x2 h.g23.c3236 (neg2 b119) (neg2 b70)
  have b14 : ¬ v 14 := u6x0 (d16665 v h) (neg2 b2) (neg2 b4) b153 b189 (neg2 b34)
  have b16 : ¬ v 16 := u8x0 (d16666 v h) (neg2 b2) (neg2 b4) b153 b189 (neg2 b34) (neg2 b57) (neg2 b3)
  exact u5x5 h.g10.c1119 b6 b73 b74 b14 b16

theorem d16671 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 58 ∨ ¬ v 101 ∨ ¬ v 80 ∨ v 59 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 57 ∨ v 17 ∨ ¬ v 79 ∨ v 71 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b74 : v 74 := u5x2 h.g14.c1684 b27 b73 (neg2 b79) (neg2 b80)
  have b75 : v 75 := u8x1 (d16652 v h) b76 b59 b27 (neg2 b25) (neg2 b57) b73 (neg2 b79)
  have b95 : ¬ v 95 := u5x3 h.g21.c2920 b59 b73 b62 b76
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b31 : ¬ v 31 := u4x1 h.g7.c594 (neg2 b25) (neg2 b57) (neg2 b63)
  have b61 : v 61 := u5x1 h.g21.c2891 b58 b62 b71 (neg2 b96)
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b23 : ¬ v 23 := u4x1 h.g6.c500 (neg2 b21) (neg2 b61) (neg2 b63)
  exact u9x9 (d12830 v h) b14 b215 b251 b143 b179 b23 (neg2 b101) b249 b105

theorem d16672 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : v 6 := u9x0 (d16670 v h) (neg2 b25) (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) (neg2 b3) b33
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b80 : v 80 := u10x1 (d16661 v h) (neg2 b6) (neg2 b25) (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) (neg2 b3) b33
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b74 : v 74 := u5x2 h.g14.c1684 b27 b73 (neg2 b79) (neg2 b80)
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b26 : v 26 := u7x5 (d14913 v h) (neg2 b79) b155 b119 b154 b118 (neg2 b80)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b76 : v 76 := u12x0 (d16671 v h) b58 (neg2 b101) (neg2 b80) b59 b27 (neg2 b25) (neg2 b57) b17 (neg2 b79) b71 (neg2 b3)
  have b75 : ¬ v 75 := u4x1 (d16376 v h) (neg2 b76) b17 b114
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b96 : ¬ v 96 := u5x4 h.g21.c2918 b59 b73 b62 b75
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b34 : ¬ v 34 := u11x1 (d16656 v h) (neg2 b115) (neg2 b26) (neg2 b2) b59 b27 (neg2 b25) (neg2 b57) b17 (neg2 b79) b33
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b120 : ¬ v 120 := u3x0 h.g23.c3249 (neg2 b95) b58
  exact u8x8 (d16659 v h) (neg2 b76) b154 b156 b120 b155 b119 b18 b118

theorem d16673 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 189 ∨ v 153 ∨ ¬ v 2 ∨ v 68 ∨ ¬ v 106 ∨ v 59 ∨ v 25 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b35 : v 35 := u5x1 h.g36.c4666 b5 b153 b189 b59
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d16674 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 9 ∨ ¬ v 5 ∨ ¬ v 37 ∨ ¬ v 21 ∨ v 194 ∨ v 230 ∨ v 158 ∨ v 189 ∨ v 153 ∨ ¬ v 69 ∨ v 12 ∨ ¬ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b8 : v 8 := u5x0 h.g11.c1243 (neg2 b69) b12 b14 b80
  have b39 : v 39 := u5x1 h.g43.c5883 b14 b158 b194 b230
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b37) (neg2 b39)
  have b20 : ¬ v 20 := u7x5 (d9533 v h) b225 b9 (neg2 b21) b189 b153 b7
  exact u5x5 h.g13.c1451 b20 b77 (neg2 b74) b23 b80

theorem d16675 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 5 ∨ v 77 ∨ ¬ v 37 ∨ ¬ v 21 ∨ v 194 ∨ v 230 ∨ v 158 ∨ v 189 ∨ v 153 ∨ ¬ v 69 ∨ v 12 ∨ ¬ v 74 ∨ v 80 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b14 : v 14 := u16x0 (d16674 v h) b9 (neg2 b5) (neg2 b37) (neg2 b21) b194 b230 b158 b189 b153 (neg2 b69) b12 (neg2 b74) b80 (neg2 b6) b77
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b37) (neg2 b39)
  have b20 : v 20 := u5x0 h.g13.c1451 b77 (neg2 b74) b23 b80
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b7 : v 7 := u7x6 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20)
  have b8 : v 8 := u5x0 h.g38.c4989 b36 b158 b194 b230
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d16676 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 21 ∨ v 194 ∨ v 230 ∨ v 158 ∨ ¬ v 27 ∨ v 189 ∨ v 153 ∨ ¬ v 69 ∨ v 12 ∨ ¬ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  exact u15x15 (d16675 v h) b9 (neg2 b5) b77 (neg2 b37) (neg2 b21) b194 b230 b158 b189 b153 (neg2 b69) b12 (neg2 b74) b80 (neg2 b6)

theorem d16677 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 78 ∨ v 194 ∨ v 230 ∨ v 158 ∨ ¬ v 69 ∨ ¬ v 62 ∨ v 80 ∨ v 77 ∨ ¬ v 57 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b8 : v 8 := u5x0 h.g11.c1243 (neg2 b69) b12 b14 b80
  have b39 : v 39 := u5x1 h.g43.c5883 b14 b158 b194 b230
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g8.c698 (neg2 b38) (neg2 b39) (neg2 b62)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d16678 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 121 ∨ v 158 ∨ v 193 ∨ v 229 ∨ v 192 ∨ v 228 ∨ v 26 ∨ ¬ v 27 ∨ v 189 ∨ v 153 ∨ v 227 ∨ ¬ v 62 ∨ ¬ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 77 ∨ ¬ v 57 ∨ v 18 ∨ v 71 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b29 : ¬ v 29 := u14x0 (d16676 v h) (neg2 b21) b194 b230 b158 (neg2 b27) b189 b153 (neg2 b69) b12 (neg2 b74) b80 (neg2 b6) b77
  have b78 : ¬ v 78 := u5x2 h.g14.c1662 b26 b29 b71 b72
  have b14 : v 14 := u11x0 (d16677 v h) b78 b194 b230 b158 (neg2 b69) (neg2 b62) b80 b77 (neg2 b57) (neg2 b3)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b8 : ¬ v 8 := u4x1 h.g4.c339 (neg2 b3) (neg2 b57) (neg2 b60)
  have b36 : ¬ v 36 := u4x0 h.g8.c692 (neg2 b38) (neg2 b60) (neg2 b62)
  exact u5x5 h.g38.c4989 b8 b36 b158 b194 b230

theorem d16679 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 27 ∨ v 189 ∨ v 153 ∨ v 227 ∨ ¬ v 106 ∨ ¬ v 62 ∨ ¬ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 25 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ v 71 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : ¬ v 26 := u10x0 (d16673 v h) (neg2 b27) b189 b153 (neg2 b2) b68 (neg2 b106) b59 b25 (neg2 b79)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b4 : v 4 := u21x0 (d16678 v h) (neg2 b121) b158 b193 b229 b192 b228 b26 (neg2 b27) b189 b153 b227 (neg2 b62) (neg2 b74) b80 (neg2 b6) b77 (neg2 b57) b18 b71 (neg2 b3)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b58 : ¬ v 58 := u4x3 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b57)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b35 : v 35 := u5x1 h.g36.c4666 b5 b153 b189 b59
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b382 : ¬ v 382 := u3x0 h.g55.c7434 (neg2 b122) b58
  have b354 : ¬ v 354 := u3x0 h.g53.c7202 (neg2 b122) b58
  have b96 : ¬ v 96 := u3x1 h.g23.c3257 (neg2 b121) b58
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b67 : v 67 := u8x5 (d12482 v h) (neg2 b35) (neg2 b3) (neg2 b29) b68 (neg2 b6) b66 (neg2 b27)
  have b199 : ¬ v 199 := u7x1 (d9241 v h) (neg2 b163) b382 b354 b326 b93 b59
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b42 : v 42 := u5x4 (d8903 v h) b18 b58 (neg2 b266) b199
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  exact u5x5 h.g33.c4221 b17 b127 b41 b199 b235

theorem d16681 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 75 ∨ ¬ v 6 ∨ v 76 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x1 h.g9.c761 (neg2 b49) (neg2 b57) (neg2 b62)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d16682 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 34 ∨ v 189 ∨ v 153 ∨ ¬ v 2 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b38 : ¬ v 38 := u4x1 h.g8.c683 (neg2 b34) (neg2 b58) (neg2 b62)
  have b11 : ¬ v 11 := u4x1 h.g2.c179 (neg2 b2) (neg2 b58) (neg2 b62)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d16683 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ v 4 ∨ v 58 ∨ v 192 ∨ v 120 ∨ v 228 ∨ v 26 ∨ ¬ v 27 ∨ v 193 ∨ v 189 ∨ v 153 ∨ v 227 ∨ ¬ v 62 ∨ ¬ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 77 ∨ ¬ v 57 ∨ v 18 ∨ v 71 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b229 : v 229 := u21x4 (d16678 v h) b4 (neg2 b121) b158 b193 b192 b228 b26 (neg2 b27) b189 b153 b227 (neg2 b62) (neg2 b74) b80 (neg2 b6) b77 (neg2 b57) b18 b71 (neg2 b3)
  have b96 : ¬ v 96 := u3x1 h.g23.c3257 (neg2 b121) b58
  exact u2x2 h.g31.c3946 (neg2 b229) b96

theorem d16684 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 116 ∨ ¬ v 62 ∨ v 75 ∨ ¬ v 6 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x1 h.g8.c733 (neg2 b41) (neg2 b57) (neg2 b62)
  exact u5x5 h.g18.c2268 b43 b73 b46 b75 (neg2 b88)

theorem d16685 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 157 ∨ v 193 ∨ v 189 ∨ v 153 ∨ v 227 ∨ ¬ v 106 ∨ ¬ v 62 ∨ ¬ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 25 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ v 71 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b26 : ¬ v 26 := u10x0 (d16673 v h) (neg2 b27) b189 b153 (neg2 b2) b68 (neg2 b106) b59 b25 (neg2 b79)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b34 : v 34 := u18x0 (d16679 v h) (neg2 b27) b189 b153 b227 (neg2 b106) (neg2 b62) (neg2 b74) b80 (neg2 b6) b25 (neg2 b57) b18 b17 (neg2 b79) b71 (neg2 b3) b118
  have b58 : ¬ v 58 := u6x0 (d16682 v h) (neg2 b34) b189 b153 (neg2 b2) (neg2 b62)
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b4 : v 4 := u22x1 (d16683 v h) b158 b58 b192 b120 b228 b26 (neg2 b27) b193 b189 b153 b227 (neg2 b62) (neg2 b74) b80 (neg2 b6) b77 (neg2 b57) b18 b71 (neg2 b3) b118
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  exact u5x5 h.g36.c4666 b5 b35 b153 b189 b59

theorem d16686 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 75 ∨ ¬ v 6 ∨ v 76 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x1 h.g8.c733 (neg2 b41) (neg2 b57) (neg2 b62)
  exact u5x5 h.g18.c2267 b43 b73 b46 b75 b76

theorem d16687 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 235 ∨ ¬ v 30 ∨ v 78 ∨ v 233 ∨ ¬ v 84 ∨ ¬ v 101 ∨ ¬ v 62 ∨ v 75 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b58 : ¬ v 58 := u4x2 h.g7.c599 (neg2 b26) (neg2 b30) (neg2 b62)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b5 : v 5 := u4x3 (d7889 v h) b75 b76 b11
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b234 : v 234 := u4x3 (d12728 v h) (neg2 b235) b231 b233
  exact u3x3 h.g31.c3984 (neg2 b234) (neg2 b84) b35

theorem d16688 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 25 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b94 : ¬ v 94 := u5x2 h.g21.c2908 b59 b73 b75 b76
  have b74 : v 74 := u5x2 h.g21.c2899 b59 b73 b75 b76
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b153 : ¬ v 153 := u4x0 (d16319 v h) b152 b150 b151
  have b189 : ¬ v 189 := u4x0 (d16337 v h) b188 b186 b187
  have b49 : ¬ v 49 := u7x0 (d16681 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b88 : ¬ v 88 := u8x0 (d16684 v h) (neg2 b116) (neg2 b62) b75 (neg2 b6) (neg2 b57) b73 (neg2 b3)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b27 : ¬ v 27 := u19x0 (d16685 v h) b157 b193 b189 b153 b227 (neg2 b106) (neg2 b62) (neg2 b74) b80 (neg2 b6) b25 (neg2 b57) b18 b17 (neg2 b79) b71 (neg2 b3) b118
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b41 : ¬ v 41 := u7x0 (d16686 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b235 : v 235 := u5x4 h.g34.c4281 b17 b33 b41 b49
  have b240 : v 240 := u4x0 (d8044 v h) b25 b49 b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b26 : ¬ v 26 := u13x0 (d16687 v h) (neg2 b235) (neg2 b30) b78 b233 (neg2 b84) (neg2 b101) (neg2 b62) b75 b80 (neg2 b6) b76 b77
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b160 : v 160 := u8x5 (d11105 v h) b88 b155 b265 b156 b161 b159 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b44 : v 44 := u7x0 (d9105 v h) (neg2 b204) b320 b348 b376 b292 (neg2 b240)
  have b52 : ¬ v 52 := u4x3 h.g8.c714 (neg2 b43) (neg2 b44) (neg2 b51)
  have b20 : ¬ v 20 := u4x1 h.g5.c434 (neg2 b19) (neg2 b43) (neg2 b44)
  have b55 : v 55 := u5x3 h.g20.c2661 b52 b77 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  exact u4x4 h.g5.c465 (neg2 b19) (neg2 b23) (neg2 b51) (neg2 b55)

theorem d16689 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 158 ∨ v 193 ∨ v 229 ∨ v 72 ∨ ¬ v 8 ∨ v 14 ∨ ¬ v 63 ∨ v 62 ∨ ¬ v 27 ∨ v 189 ∨ v 153 ∨ ¬ v 69 ∨ ¬ v 2 ∨ v 68 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 191 ∨ v 227 ∨ v 228 ∨ v 192 ∨ v 59 ∨ ¬ v 6 ∨ v 76 ∨ v 25 ∨ ¬ v 79 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b10 : ¬ v 10 := u4x1 h.g2.c215 (neg2 b8) (neg2 b20) (neg2 b21)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b39 : v 39 := u5x1 h.g43.c5883 b14 b158 b194 b230
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b61 : ¬ v 61 := u4x2 h.g8.c696 (neg2 b37) (neg2 b39) (neg2 b63)
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b66 : ¬ v 66 := u5x2 h.g10.c936 b5 b9 b13 b76
  have b35 : v 35 := u5x1 h.g36.c4666 b5 b153 b189 b59
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d16690 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ v 189 ∨ v 153 ∨ ¬ v 2 ∨ v 59 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b35 : v 35 := u5x1 h.g36.c4666 b5 b153 b189 b59
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d16691 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 72 ∨ ¬ v 8 ∨ v 14 ∨ ¬ v 63 ∨ v 62 ∨ ¬ v 27 ∨ v 189 ∨ v 153 ∨ ¬ v 84 ∨ v 154 ∨ ¬ v 69 ∨ ¬ v 2 ∨ v 68 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 155 ∨ v 191 ∨ v 227 ∨ v 228 ∨ v 192 ∨ v 156 ∨ v 59 ∨ ¬ v 6 ∨ v 76 ∨ v 25 ∨ ¬ v 79 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b4 : ¬ v 4 := u7x0 (d16690 v h) (neg2 b8) b189 b153 (neg2 b2) b59 (neg2 b6)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  exact u27x27 (d16689 v h) b4 b158 b193 b229 b72 (neg2 b8) b14 (neg2 b63) b62 (neg2 b27) b189 b153 (neg2 b69) (neg2 b2) b68 (neg2 b21) (neg2 b20) b191 b227 b228 b192 b59 (neg2 b6) b76 b25 (neg2 b79) b71

theorem d16692 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 34 ∨ ¬ v 63 ∨ v 189 ∨ v 153 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b39 : ¬ v 39 := u4x1 h.g8.c684 (neg2 b34) (neg2 b58) (neg2 b63)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d16693 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 27 ∨ v 189 ∨ v 153 ∨ v 94 ∨ ¬ v 84 ∨ v 68 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 155 ∨ v 191 ∨ v 227 ∨ v 119 ∨ ¬ v 101 ∨ v 120 ∨ v 228 ∨ v 192 ∨ v 156 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 25 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b95 : ¬ v 95 := u5x3 h.g21.c2920 b59 b73 b62 b76
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b213 : ¬ v 213 := u3x0 h.g30.c3841 (neg2 b69) b14
  have b249 : ¬ v 249 := u3x0 h.g32.c4073 (neg2 b69) b14
  have b177 : ¬ v 177 := u3x0 h.g27.c3609 (neg2 b69) b14
  have b8 : v 8 := u5x0 h.g11.c1234 (neg2 b69) (neg2 b70) b14 b80
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  have b34 : v 34 := u28x0 (d16691 v h) b72 (neg2 b8) b14 (neg2 b63) b62 (neg2 b27) b189 b153 (neg2 b84) b154 (neg2 b69) (neg2 b2) b68 (neg2 b21) (neg2 b20) b155 b191 b227 b228 b192 b156 b59 (neg2 b6) b76 b25 (neg2 b79) b71
  have b58 : ¬ v 58 := u6x0 (d16692 v h) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b121 : ¬ v 121 := u3x0 h.g23.c3257 (neg2 b96) b58
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d16694 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ v 355 ∨ v 93 ∨ v 58 ∨ ¬ v 62 ∨ ¬ v 27 ∨ v 189 ∨ v 153 ∨ v 94 ∨ ¬ v 69 ∨ v 68 ∨ ¬ v 21 ∨ v 227 ∨ v 119 ∨ ¬ v 74 ∨ v 120 ∨ v 228 ∨ v 80 ∨ ¬ v 6 ∨ v 25 ∨ ¬ v 57 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b354 : ¬ v 354 := u3x0 h.g53.c7202 (neg2 b122) b58
  have b96 : ¬ v 96 := u3x1 h.g23.c3257 (neg2 b121) b58
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b194 : ¬ v 194 := u3x1 h.g53.c7218 (neg2 b356) b58
  have b29 : ¬ v 29 := u14x0 (d16676 v h) (neg2 b21) b194 b230 b158 (neg2 b27) b189 b153 (neg2 b69) b12 (neg2 b74) b80 (neg2 b6) b77
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b78 : ¬ v 78 := u5x2 h.g14.c1584 b25 b29 (neg2 b79) b68
  have b60 : v 60 := u5x0 h.g21.c2983 b77 b78 (neg2 b95) b80
  have b8 : ¬ v 8 := u4x1 h.g4.c339 (neg2 b3) (neg2 b57) (neg2 b60)
  have b36 : ¬ v 36 := u4x0 h.g8.c692 (neg2 b38) (neg2 b60) (neg2 b62)
  exact u5x5 h.g38.c4989 b8 b36 b158 b194 b230

theorem d16695 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 189 ∨ v 153 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 74 ∨ v 120 ∨ v 228 ∨ v 192 ∨ v 156 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 25 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b62 : v 62 := u29x0 (d16693 v h) (neg2 b27) b189 b153 b94 (neg2 b84) b68 (neg2 b21) (neg2 b20) b155 b191 b227 b119 (neg2 b101) b120 b228 b192 b156 b80 (neg2 b6) b76 b25 (neg2 b57) b73 (neg2 b79) (neg2 b70) b71 (neg2 b3) b81
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b34 : v 34 := u18x0 (d16679 v h) (neg2 b27) b189 b153 b227 (neg2 b106) (neg2 b62) (neg2 b74) b80 (neg2 b6) b25 (neg2 b57) b18 b17 (neg2 b79) b71 (neg2 b3) b118
  have b58 : ¬ v 58 := u6x0 (d16682 v h) (neg2 b34) b189 b153 (neg2 b2) (neg2 b62)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b158 : v 158 := u24x0 (d16694 v h) b355 b93 b58 (neg2 b62) (neg2 b27) b189 b153 b94 (neg2 b69) b68 (neg2 b21) b227 b119 (neg2 b74) b120 b228 b80 (neg2 b6) b25 (neg2 b57) (neg2 b79) (neg2 b3) b118
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b194 : ¬ v 194 := u4x1 (d15659 v h) b18 (neg2 b158) b265
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b46 : ¬ v 46 := u4x1 h.g8.c733 (neg2 b41) (neg2 b57) (neg2 b62)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b122 : v 122 := u5x1 h.g41.c5522 b12 b46 b194 b230
  exact u3x3 h.g53.c7202 (neg2 b354) (neg2 b122) b58

theorem d16696 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 190 ∨ v 226 ∨ v 72 ∨ ¬ v 8 ∨ v 14 ∨ ¬ v 63 ∨ v 62 ∨ ¬ v 30 ∨ v 189 ∨ v 153 ∨ ¬ v 84 ∨ v 154 ∨ ¬ v 2 ∨ v 68 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 155 ∨ v 191 ∨ v 227 ∨ v 228 ∨ v 192 ∨ v 156 ∨ ¬ v 6 ∨ v 76 ∨ v 25 ∨ ¬ v 79 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b10 : ¬ v 10 := u4x1 h.g2.c215 (neg2 b8) (neg2 b20) (neg2 b21)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b39 : v 39 := u5x1 h.g43.c5883 b14 b158 b194 b230
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b61 : ¬ v 61 := u4x2 h.g8.c696 (neg2 b37) (neg2 b39) (neg2 b63)
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b58 : v 58 := u5x0 h.g21.c2890 b61 b62 b71 b72
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b66 : ¬ v 66 := u5x2 h.g10.c936 b5 b9 b13 b76
  have b11 : v 11 := u4x1 (d7895 v h) b76 b5 b13
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d16697 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 30 ∨ v 189 ∨ v 153 ∨ v 94 ∨ ¬ v 84 ∨ v 68 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 155 ∨ v 191 ∨ v 227 ∨ v 119 ∨ ¬ v 101 ∨ v 120 ∨ v 228 ∨ v 192 ∨ v 156 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 25 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b95 : ¬ v 95 := u5x3 h.g21.c2920 b59 b73 b62 b76
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b213 : ¬ v 213 := u3x0 h.g30.c3841 (neg2 b69) b14
  have b249 : ¬ v 249 := u3x0 h.g32.c4073 (neg2 b69) b14
  have b177 : ¬ v 177 := u3x0 h.g27.c3609 (neg2 b69) b14
  have b8 : v 8 := u5x0 h.g11.c1234 (neg2 b69) (neg2 b70) b14 b80
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  have b4 : ¬ v 4 := u7x0 (d16690 v h) (neg2 b8) b189 b153 (neg2 b2) b59 (neg2 b6)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b34 : v 34 := u28x0 (d16696 v h) b190 b226 b72 (neg2 b8) b14 (neg2 b63) b62 (neg2 b30) b189 b153 (neg2 b84) b154 (neg2 b2) b68 (neg2 b21) (neg2 b20) b155 b191 b227 b228 b192 b156 (neg2 b6) b76 b25 (neg2 b79) b71
  have b58 : ¬ v 58 := u6x0 (d16692 v h) (neg2 b34) (neg2 b63) b189 b153 (neg2 b2)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b121 : ¬ v 121 := u3x0 h.g23.c3257 (neg2 b96) b58
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d16698 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 158 ∨ v 193 ∨ v 229 ∨ ¬ v 62 ∨ v 78 ∨ ¬ v 69 ∨ v 191 ∨ v 227 ∨ v 228 ∨ v 192 ∨ v 80 ∨ v 77 ∨ ¬ v 57 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b14 : v 14 := u11x0 (d16677 v h) b78 b194 b230 b158 (neg2 b69) (neg2 b62) b80 b77 (neg2 b57) (neg2 b3)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b8 : ¬ v 8 := u4x1 h.g4.c339 (neg2 b3) (neg2 b57) (neg2 b60)
  have b36 : ¬ v 36 := u4x0 h.g8.c692 (neg2 b38) (neg2 b60) (neg2 b62)
  exact u5x5 h.g38.c4989 b8 b36 b158 b194 b230

theorem d16699 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 189 ∨ v 153 ∨ ¬ v 69 ∨ ¬ v 2 ∨ v 80 ∨ v 59 ∨ ¬ v 6 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b8 : ¬ v 8 := u7x1 (d16690 v h) (neg2 b4) b189 b153 (neg2 b2) b59 (neg2 b6)
  have b35 : v 35 := u5x1 h.g36.c4666 b5 b153 b189 b59
  have b14 : v 14 := u5x3 h.g11.c1234 b8 (neg2 b69) (neg2 b70) b80
  have b39 : ¬ v 39 := u4x3 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d16700 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 4 ∨ ¬ v 62 ∨ v 78 ∨ ¬ v 84 ∨ v 154 ∨ ¬ v 69 ∨ v 155 ∨ v 191 ∨ v 227 ∨ v 228 ∨ v 192 ∨ v 156 ∨ v 80 ∨ v 77 ∨ ¬ v 57 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  exact u15x15 (d16698 v h) b4 b158 b193 b229 (neg2 b62) b78 (neg2 b69) b191 b227 b228 b192 b80 b77 (neg2 b57) (neg2 b3)

theorem d16701 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ v 93 ∨ v 58 ∨ v 26 ∨ v 226 ∨ ¬ v 62 ∨ v 27 ∨ v 94 ∨ v 227 ∨ v 119 ∨ v 120 ∨ v 228 ∨ v 59 ∨ v 269 ∨ ¬ v 57 ∨ v 265 ∨ ¬ v 3 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b382 : ¬ v 382 := u3x0 h.g55.c7434 (neg2 b122) b58
  have b354 : ¬ v 354 := u3x0 h.g53.c7202 (neg2 b122) b58
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b96 : ¬ v 96 := u3x1 h.g23.c3257 (neg2 b121) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b60 : v 60 := u8x1 (d9069 v h) (neg2 b204) b94 b383 b355 b382 b354 b93
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b8 : ¬ v 8 := u4x1 h.g4.c339 (neg2 b3) (neg2 b57) (neg2 b60)
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b36 : v 36 := u5x1 h.g39.c4992 b8 b158 (neg2 b204) b230
  exact u4x4 h.g8.c692 (neg2 b36) (neg2 b38) (neg2 b60) (neg2 b62)

theorem d16702 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ ¬ v 57 ∨ v 18 ∨ v 17 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 3 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u9x0 (d16672 v h) (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b33
  have b75 : v 75 := u12x0 (d16688 v h) b80 (neg2 b6) b76 b25 (neg2 b57) b18 b17 (neg2 b79) b71 (neg2 b3) b33
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b68 : ¬ v 68 := u3x0 (d16339 v h) b114 b115
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b153 : ¬ v 153 := u4x0 (d16319 v h) b152 b150 b151
  have b189 : ¬ v 189 := u4x0 (d16337 v h) b188 b186 b187
  have b27 : ¬ v 27 := u22x0 (d16695 v h) b189 b153 (neg2 b21) (neg2 b20) (neg2 b74) b120 b228 b192 b156 b80 (neg2 b6) b76 b25 (neg2 b57) b18 b17 (neg2 b79) (neg2 b70) b71 (neg2 b3) b81
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b62 : v 62 := u29x0 (d16697 v h) (neg2 b30) b189 b153 b94 (neg2 b84) b68 (neg2 b21) (neg2 b20) b155 b191 b227 b119 (neg2 b101) b120 b228 b192 b156 b80 (neg2 b6) b76 b25 (neg2 b57) b73 (neg2 b79) (neg2 b70) b71 (neg2 b3) b81
  have b4 : ¬ v 4 := u9x0 (d16699 v h) b189 b153 (neg2 b69) (neg2 b2) b80 b59 (neg2 b6) (neg2 b70)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b34 : v 34 := u17x0 (d16700 v h) b4 (neg2 b62) b78 (neg2 b84) b154 (neg2 b69) b155 b191 b227 b228 b192 b156 b80 b77 (neg2 b57) (neg2 b3)
  have b26 : ¬ v 26 := u7x5 (d9148 v h) (neg2 b30) b189 (neg2 b34) b225 b153 (neg2 b2)
  have b58 : ¬ v 58 := u6x0 (d16682 v h) (neg2 b34) b189 b153 (neg2 b2) (neg2 b62)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b158 : v 158 := u18x0 (d16701 v h) b93 b58 b26 b226 (neg2 b62) b27 b94 b227 b119 b120 b228 b59 b269 (neg2 b57) b265 (neg2 b3) b118
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  exact u2x2 h.g52.c7116 (neg2 b344) b252

theorem d16704 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 72 ∨ ¬ v 121 ∨ v 62 ∨ v 101 ∨ v 95 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b93 : ¬ v 93 := u5x1 h.g20.c2863 b58 b62 b71 b72
  have b96 : ¬ v 96 := u3x1 h.g23.c3257 (neg2 b121) b58
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  exact u3x3 (d12738 v h) b58 b101 (neg2 b94)

theorem d16705 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 2 ∨ ¬ v 8 ∨ v 101 ∨ ¬ v 27 ∨ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d16706 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ v 58 ∨ v 4 ∨ v 62 ∨ v 101 ∨ v 95 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  exact u7x7 (d16704 v h) b58 b72 (neg2 b121) b62 b101 b95 b71

theorem d16707 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 153 ∨ v 189 ∨ v 155 ∨ v 62 ∨ ¬ v 8 ∨ v 101 ∨ ¬ v 63 ∨ v 95 ∨ ¬ v 27 ∨ v 74 ∨ v 120 ∨ v 156 ∨ v 80 ∨ v 59 ∨ ¬ v 6 ∨ v 76 ∨ v 115 ∨ v 71 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b4 : ¬ v 4 := u7x0 (d16690 v h) (neg2 b8) b189 b153 (neg2 b2) b59 (neg2 b6)
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b13 : v 13 := u9x0 (d16705 v h) (neg2 b2) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76
  have b58 : ¬ v 58 := u4x2 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b63)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b121 : ¬ v 121 := u7x0 (d16706 v h) b58 b4 b62 b101 b95 b71
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b69 : ¬ v 69 := u3x1 h.g25.c3460 (neg2 b154) b4
  have b93 : ¬ v 93 := u3x1 h.g25.c3465 (neg2 b154) b58
  have b96 : ¬ v 96 := u5x4 h.g20.c2837 b58 b69 b62 b71
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d16708 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 34 ∨ ¬ v 8 ∨ v 101 ∨ ¬ v 27 ∨ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 77 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : v 35 := u5x0 h.g16.c1930 b73 b74 b39 b76
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  exact u5x5 h.g16.c2011 b36 b77 b78 b39 b80

theorem d16709 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 39 ∨ ¬ v 34 ∨ ¬ v 8 ∨ v 101 ∨ ¬ v 27 ∨ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b13 : v 13 := u9x0 (d16705 v h) (neg2 b2) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d16710 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 189 ∨ v 155 ∨ v 62 ∨ v 14 ∨ ¬ v 27 ∨ v 74 ∨ v 120 ∨ v 156 ∨ v 80 ∨ v 59 ∨ ¬ v 6 ∨ v 76 ∨ v 115 ∨ v 77 ∨ v 18 ∨ v 73 ∨ ¬ v 70 ∨ v 71 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b95 : ¬ v 95 := u5x3 h.g21.c2902 b59 b73 b74 b76
  have b34 : v 34 := u20x0 (d16707 v h) b153 b189 b155 b62 (neg2 b8) b101 (neg2 b63) b95 (neg2 b27) b74 b120 b156 b80 b59 (neg2 b6) b76 b115 b71 b118
  have b39 : v 39 := u11x0 (d16708 v h) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76 b77 b73
  have b58 : ¬ v 58 := u4x2 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b63)
  have b2 : ¬ v 2 := u10x0 (d16709 v h) (neg2 b39) (neg2 b34) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76
  have b93 : v 93 := u7x1 (d9841 v h) (neg2 b107) b58 b59 b155 b18 b2
  have b72 : v 72 := u5x4 h.g20.c2863 b58 (neg2 b93) b62 b71
  have b64 : v 64 := u5x4 h.g20.c2865 b58 (neg2 b93) b62 b71
  have b13 : v 13 := u4x1 (d13824 v h) b14 (neg2 b72) (neg2 b70)
  have b15 : ¬ v 15 := u4x1 h.g2.c196 (neg2 b13) (neg2 b63) (neg2 b64)
  have b40 : ¬ v 40 := u4x1 h.g8.c700 (neg2 b39) (neg2 b63) (neg2 b64)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d16711 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 158 ∨ ¬ v 153 ∨ v 189 ∨ ¬ v 8 ∨ ¬ v 63 ∨ ¬ v 27 ∨ v 74 ∨ v 80 ∨ ¬ v 6 ∨ v 76 ∨ v 151 ∨ v 115 ∨ v 25 ∨ v 18 ∨ v 73 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b2 : v 2 := u5x0 h.g34.c4429 b34 (neg2 b158) b189 b225
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b13 : v 13 := u9x0 (d16705 v h) (neg2 b2) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76
  have b116 : v 116 := u3x0 (d16324 v h) b114 b115
  have b58 : ¬ v 58 := u4x2 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b63)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b50 : v 50 := u5x3 h.g35.c4518 b18 b34 (neg2 b158) b58
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b150 : v 150 := u4x2 (d16319 v h) (neg2 b153) b152 b151
  have b51 : v 51 := u5x0 h.g19.c2580 b73 b74 b55 b76
  have b78 : ¬ v 78 := u3x1 h.g25.c3437 (neg2 b150) b25
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

end Cached8101.EightSquare
