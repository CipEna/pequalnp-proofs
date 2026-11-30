import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup10

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d11075 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 34 ∨ v 70 ∨ v 22 ∨ ¬ v 17 ∨ ¬ v 83 ∨ v 71 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b37 : v 37 := u5x1 h.g16.c1900 b34 b70 (neg2 b83) b72
  have b29 : ¬ v 29 := u4x1 h.g6.c508 (neg2 b25) (neg2 b33) (neg2 b37)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b26 : v 26 := u5x0 h.g14.c1653 b29 b70 b71 b72
  have b18 : v 18 := u5x0 h.g12.c1427 b21 b22 b71 b72
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d11077 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 83 ∨ v 121 ∨ v 118 ∨ v 70 ∨ v 160 ∨ v 161 ∨ v 22 ∨ ¬ v 17 ∨ v 119 ∨ ¬ v 75 ∨ v 71 ∨ v 159 ∨ v 6 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b34 : v 34 := u9x1 (d11075 v h) b72 b70 b22 (neg2 b17) (neg2 b83) b71 (neg2 b25) (neg2 b33)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  exact u3x3 h.g23.c3245 (neg2 b120) (neg2 b75) b18

theorem d11078 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 23 ∨ v 19 ∨ ¬ v 17 ∨ v 113 ∨ v 124 ∨ v 119 ∨ v 114 ∨ ¬ v 74 ∨ v 231 ∨ v 39 ∨ ¬ v 75 ∨ v 71 ∨ ¬ v 38 ∨ v 159 ∨ v 6 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b118 : ¬ v 118 := u3x0 (d10758 v h) (neg2 b101) (neg2 b3)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b137 : ¬ v 137 := u3x0 h.g24.c3352 (neg2 b69) b12
  have b84 : ¬ v 84 := u13x0 (d11062 v h) b195 b232 b196 b160 b161 b233 b197 b23 b231 b39 b159 b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b163 : ¬ v 163 := u16x0 (d11077 v h) (neg2 b83) b121 b118 b70 b160 b161 b22 (neg2 b17) b119 (neg2 b75) b71 b159 b6 (neg2 b25) (neg2 b33)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b54 : v 54 := u5x3 h.g42.c5592 b22 b127 b163 (neg2 b248)
  have b34 : v 34 := u9x1 (d11075 v h) b72 b70 b22 (neg2 b17) (neg2 b83) b71 (neg2 b25) (neg2 b33)
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b50 : ¬ v 50 := u4x2 h.g7.c655 (neg2 b34) (neg2 b38) (neg2 b54)
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b235 : ¬ v 235 := u3x1 h.g49.c6854 (neg2 b312) b19
  exact u5x5 h.g35.c4453 b18 b127 b163 b50 b235

theorem d11079 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 113 ∨ v 124 ∨ v 119 ∨ v 114 ∨ ¬ v 74 ∨ v 231 ∨ ¬ v 75 ∨ ¬ v 14 ∨ v 71 ∨ ¬ v 38 ∨ v 159 ∨ ¬ v 3 ∨ ¬ v 27 ∨ v 105 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b70 : v 70 := u20x0 (d11078 v h) b23 b19 (neg2 b17) b113 b124 b119 b114 (neg2 b74) b231 b39 (neg2 b75) b71 (neg2 b38) b159 b6 (neg2 b3) b35 (neg2 b25) (neg2 b33)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b195 : v 195 := u13x1 (d11062 v h) (neg2 b84) b232 b196 b160 b161 b233 b197 b23 b231 b39 b159 b35
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b55 : v 55 := u5x3 h.g43.c5970 b23 b39 b163 b235
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  exact u4x4 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49) (neg2 b55)

theorem d11080 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 41 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b3 : v 3 := u6x0 (d11058 v h) (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b57 : ¬ v 57 := u7x0 (d11067 v h) (neg2 b38) (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b71 : ¬ v 71 := u5x3 h.g10.c1132 b6 b73 b12 b76
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b75 : v 75 := u5x3 h.g10.c1129 b6 b73 b12 b76
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b82 : ¬ v 82 := u5x2 h.g16.c1939 b35 b73 b39 b76
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b1 : ¬ v 1 := u8x0 (d11071 v h) (neg2 b14) (neg2 b38) (neg2 b3) (neg2 b27) b76 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : ¬ v 17 := u17x0 (d11079 v h) b113 b124 b119 b114 (neg2 b74) b231 (neg2 b75) (neg2 b14) b71 (neg2 b38) b159 (neg2 b3) (neg2 b27) b105 (neg2 b25) (neg2 b33)
  have b49 : v 49 := u4x2 (d8019 v h) b41 b57 b17
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  exact u5x5 h.g19.c2598 b51 b73 b54 b55 b76

theorem d11081 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 39 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u6x0 (d11058 v h) (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b12 : v 12 := u5x2 h.g10.c1135 b6 b73 b14 b76
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  exact u5x5 h.g19.c2598 b51 b73 b54 b55 b76

theorem d11082 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u6x0 (d11058 v h) (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b38 : ¬ v 38 := u7x0 (d11080 v h) b41 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b75 : v 75 := u5x3 h.g16.c1942 b35 b73 b38 b76
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b57 : ¬ v 57 := u7x0 (d11060 v h) (neg2 b39) (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b12 : v 12 := u5x2 h.g10.c1135 b6 b73 b14 b76
  have b70 : ¬ v 70 := u5x2 h.g10.c1126 b6 b73 b14 b76
  have b74 : v 74 := u5x2 h.g10.c1117 b6 b73 b14 b76
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b49 : ¬ v 49 := u7x0 (d11081 v h) (neg2 b39) (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d11083 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 3 ∨ v 35 ∨ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  exact u4x4 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41) (neg2 b47)

theorem d11084 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b3 : v 3 := u6x0 (d11058 v h) (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b41 : v 41 := u6x0 (d11082 v h) (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b12 : ¬ v 12 := u8x0 (d11083 v h) b43 (neg2 b41) (neg2 b3) b35 b76 b73 (neg2 b33)
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  have b38 : v 38 := u5x2 h.g16.c1948 b35 b73 b39 b76
  exact u4x4 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41) (neg2 b46)

theorem d11085 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d11087 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 43 ∨ v 41 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b225 : ¬ v 225 := u4x2 (d8512 v h) b41 b43 (neg2 b199)
  exact u5x5 h.g36.c4685 b5 b35 b43 (neg2 b199) b225

theorem d11090 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b59 : v 59 := u8x3 (d11047 v h) (neg2 b57) (neg2 b31) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  exact u4x4 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57) (neg2 b59)

theorem d11091 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  exact u5x5 h.g19.c2598 b51 b73 b54 b55 b76

theorem d11093 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 235 ∨ v 309 ∨ ¬ v 83 ∨ v 23 ∨ v 19 ∨ ¬ v 74 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b216 : v 216 := u2x1 h.g52.c7133 (neg2 b346)
  exact u3x3 h.g49.c6849 (neg2 b311) (neg2 b216) b23

theorem d11095 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 265 ∨ v 309 ∨ ¬ v 83 ∨ v 23 ∨ v 19 ∨ ¬ v 74 ∨ v 35 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b163 : ¬ v 163 := u8x0 (d11093 v h) (neg2 b235) b309 (neg2 b83) b23 b19 (neg2 b74) b35
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  exact u2x2 h.g49.c6835 (neg2 b310) b176

theorem d11096 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 311 ∨ v 346 ∨ v 309 ∨ ¬ v 83 ∨ v 23 ∨ v 19 ∨ ¬ v 74 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b347 : v 347 := u4x3 h.g52.c7149 (neg2 b83) b345 b346
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b252 : v 252 := u2x1 h.g52.c7141 (neg2 b347)
  exact u3x3 h.g49.c6857 (neg2 b312) (neg2 b252) b23

theorem d11097 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 46 ∨ v 139 ∨ v 126 ∨ v 138 ∨ v 125 ∨ v 23 ∨ v 22 ∨ v 19 ∨ v 124 ∨ ¬ v 74 ∨ v 35 ∨ v 14 ∨ v 111 ∨ v 30 ∨ v 12 ∨ v 27 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b137 : ¬ v 137 := u3x0 h.g24.c3354 (neg2 b77) b30
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b235 : ¬ v 235 := u9x0 (d11095 v h) b265 b309 (neg2 b83) b23 b19 (neg2 b74) b35 b12
  have b199 : v 199 := u5x3 h.g42.c5603 b22 b127 b46 b235
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b163 : ¬ v 163 := u9x0 (d11096 v h) b311 b346 b309 (neg2 b83) b23 b19 (neg2 b74) b35
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b347 : v 347 := u4x3 h.g52.c7149 (neg2 b83) b345 b346
  have b252 : ¬ v 252 := u3x1 h.g49.c6857 (neg2 b312) b23
  exact u2x2 h.g52.c7141 (neg2 b347) b252

theorem d11098 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 31 ∨ ¬ v 38 ∨ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  exact u4x4 (d7895 v h) b76 b11 b5 b13

theorem d11099 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 66 ∨ v 5 ∨ v 235 ∨ v 127 ∨ ¬ v 7 ∨ v 78 ∨ ¬ v 46 ∨ ¬ v 83 ∨ v 67 ∨ v 1 ∨ v 161 ∨ v 160 ∨ v 23 ∨ v 49 ∨ v 57 ∨ v 41 ∨ v 35 ∨ v 39 ∨ ¬ v 38 ∨ v 27 ∨ v 76 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b13 : v 13 := u4x3 (d7895 v h) b76 b11 b5
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b37 : ¬ v 37 := u4x0 h.g7.c639 (neg2 b38) (neg2 b45) (neg2 b46)
  have b62 : ¬ v 62 := u4x3 h.g8.c751 (neg2 b45) (neg2 b46) (neg2 b61)
  have b54 : ¬ v 54 := u4x3 h.g8.c723 (neg2 b45) (neg2 b46) (neg2 b53)
  have b163 : v 163 := u5x2 h.g42.c5593 b22 b127 b54 b62
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b47 : v 47 := u5x2 h.g43.c5982 b23 b39 b199 b235
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b44 : ¬ v 44 := u4x2 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b47)
  have b36 : v 36 := u5x0 h.g17.c2062 b37 b78 (neg2 b83) b80
  have b20 : v 20 := u5x0 h.g39.c5034 b127 b44 b199 b235
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d11101 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 44 ∨ v 66 ∨ v 235 ∨ v 127 ∨ v 78 ∨ ¬ v 46 ∨ v 67 ∨ v 196 ∨ v 197 ∨ v 23 ∨ v 22 ∨ v 49 ∨ v 39 ∨ v 79 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b199 : v 199 := u5x3 h.g43.c5964 b23 b39 b163 b235
  have b54 : v 54 := u5x3 h.g42.c5591 b22 b127 b163 b235
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b80 : ¬ v 80 := u3x1 h.g29.c3751 (neg2 b198) b27
  have b53 : v 53 := u5x1 h.g19.c2467 b49 b66 b67 (neg2 b92)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  exact u4x4 h.g8.c723 (neg2 b45) (neg2 b46) (neg2 b53) (neg2 b54)

theorem d11102 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 235 ∨ v 127 ∨ ¬ v 106 ∨ ¬ v 46 ∨ ¬ v 83 ∨ v 67 ∨ v 1 ∨ v 161 ∨ v 196 ∨ v 160 ∨ v 197 ∨ v 23 ∨ v 49 ∨ v 57 ∨ v 41 ∨ v 35 ∨ v 39 ∨ v 79 ∨ ¬ v 38 ∨ v 27 ∨ v 76 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b11 : v 11 := u23x0 (d11099 v h) b66 b5 b235 b127 (neg2 b7) b78 (neg2 b46) (neg2 b83) b67 b1 b161 b160 b23 b49 b57 b41 b35 b39 (neg2 b38) b27 b76 (neg2 b33)
  have b36 : ¬ v 36 := u4x2 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b38)
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b163 : v 163 := u16x0 (d11101 v h) b44 b66 b235 b127 b78 (neg2 b46) b67 b196 b197 b23 b22 b49 b39 b79 b27
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b37 : v 37 := u5x1 h.g17.c2062 b36 b78 (neg2 b83) b80
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d11104 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 44 ∨ v 34 ∨ v 26 ∨ v 201 ∨ v 237 ∨ v 8 ∨ v 265 ∨ v 238 ∨ v 202 ∨ v 200 ∨ v 236 ∨ v 35 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b168 : v 168 := u5x2 h.g36.c4582 b26 b34 b204 b240
  have b163 : ¬ v 163 := u5x2 h.g38.c4835 b27 b35 b204 b240
  have b262 : ¬ v 262 := u3x0 h.g45.c6441 (neg2 b168) b8
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d11105 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 155 ∨ v 265 ∨ v 156 ∨ v 161 ∨ v 160 ∨ v 159 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d11106 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b6 : v 6 := u5x0 h.g10.c1135 b73 b12 b14 b76
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b82 : ¬ v 82 := u5x2 h.g16.c1939 b35 b73 b39 b76
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b41 : ¬ v 41 := u8x0 (d11085 v h) (neg2 b6) (neg2 b3) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b57 : ¬ v 57 := u8x0 (d11090 v h) (neg2 b6) (neg2 b3) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b236 : ¬ v 236 := u2x0 h.g31.c3988 b93
  have b49 : ¬ v 49 := u8x0 (d11091 v h) (neg2 b6) (neg2 b3) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b200 : ¬ v 200 := u2x0 h.g29.c3756 b89
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b84 : ¬ v 84 := u13x0 (d11062 v h) b195 b232 b196 b160 b161 b233 b197 b23 b231 b39 b159 b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b1 : ¬ v 1 := u8x0 (d11098 v h) (neg2 b6) (neg2 b3) (neg2 b31) (neg2 b38) b76 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b46 : v 46 := u18x1 (d11097 v h) (neg2 b83) b139 b126 b138 b125 b23 b22 b19 b124 (neg2 b74) b35 b14 b111 b30 b12 b27 b105
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b202 : ¬ v 202 := u2x0 h.g29.c3772 b91
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b137 : ¬ v 137 := u3x0 h.g24.c3354 (neg2 b77) b30
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b235 : ¬ v 235 := u9x0 (d11095 v h) b265 b309 (neg2 b83) b23 b19 (neg2 b74) b35 b12
  have b5 : v 5 := u23x0 (d11102 v h) b235 b127 (neg2 b106) (neg2 b46) (neg2 b83) b67 b1 b161 b196 b160 b197 b23 b49 b57 b41 b35 b39 b79 (neg2 b38) b27 b76 (neg2 b33)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b69 : ¬ v 69 := u3x1 h.g22.c3162 (neg2 b109) b8
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b44 : v 44 := u14x1 (d11104 v h) (neg2 b88) b34 b26 b201 b237 b8 b265 b238 b202 b200 b236 b35 b27
  have b36 : ¬ v 36 := u4x0 h.g7.c636 (neg2 b38) (neg2 b44) (neg2 b46)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b37 : v 37 := u5x1 h.g17.c2062 b36 b78 (neg2 b83) b80
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  exact u4x4 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33) (neg2 b37)

theorem d11107 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ ¬ v 109 ∨ ¬ v 7 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b36 : v 36 := u3x2 h.g22.c3164 (neg2 b109) (neg2 b81)
  exact u4x4 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33) (neg2 b36)

theorem d11108 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 26 ∨ v 110 ∨ v 35 ∨ v 3 ∨ ¬ v 75 ∨ v 79 ∨ v 30 ∨ ¬ v 38 ∨ v 12 ∨ v 27 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b245 : ¬ v 245 := u3x0 h.g32.c4050 (neg2 b77) b30
  have b137 : ¬ v 137 := u3x0 h.g24.c3354 (neg2 b77) b30
  have b209 : ¬ v 209 := u3x0 h.g29.c3818 (neg2 b77) b30
  have b113 : ¬ v 113 := u4x0 (d11107 v h) (neg2 b109) (neg2 b7) (neg2 b33)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b72 : v 72 := u5x4 h.g14.c1644 b26 (neg2 b77) b30 b71
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d11109 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ v 78 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 44 ∨ ¬ v 70 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b5 : v 5 := u2x1 (d7947 v h) (neg2 b159)
  have b77 : ¬ v 77 := u3x1 h.g26.c3495 (neg2 b159) b27
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b43 : v 43 := u5x0 h.g18.c2273 b73 b46 b47 b76
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d11110 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 6 ∨ ¬ v 44 ∨ ¬ v 18 ∨ v 35 ∨ v 3 ∨ ¬ v 75 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b161 : v 161 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b19 : v 19 := u3x2 h.g26.c3510 (neg2 b161) (neg2 b75)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b46 : v 46 := u5x2 h.g18.c2270 b43 b73 (neg2 b87) b76
  have b41 : ¬ v 41 := u4x2 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b46)
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  exact u5x5 h.g34.c4429 b2 b34 (neg2 b158) b189 b225

theorem d11111 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 159 ∨ v 162 ∨ v 34 ∨ ¬ v 163 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 35 ∨ v 3 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b161 : ¬ v 161 := u13x0 (d11110 v h) (neg2 b7) b34 (neg2 b6) (neg2 b44) (neg2 b18) b35 b3 (neg2 b75) (neg2 b38) b76 b73 (neg2 b33)
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b42 : v 42 := u3x2 h.g22.c3107 (neg2 b102) (neg2 b86)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b2 : ¬ v 2 := u4x0 h.g1.c121 (neg2 b7) (neg2 b42) (neg2 b44)
  have b43 : ¬ v 43 := u4x3 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b42)
  have b47 : v 47 := u5x3 h.g18.c2265 b43 b73 (neg2 b86) (neg2 b88)
  have b41 : ¬ v 41 := u4x2 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c133 (neg2 b7) (neg2 b44) (neg2 b47)
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d11112 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 6 ∨ ¬ v 44 ∨ ¬ v 74 ∨ v 35 ∨ ¬ v 102 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b42 : v 42 := u3x2 h.g22.c3107 (neg2 b102) (neg2 b86)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b24 : ¬ v 24 := u4x3 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19)
  have b21 : ¬ v 21 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b19)
  have b20 : ¬ v 20 := u4x1 h.g5.c429 (neg2 b18) (neg2 b42) (neg2 b44)
  exact u5x5 h.g13.c1504 b20 b21 (neg2 b74) (neg2 b75) b24

theorem d11113 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 34 ∨ ¬ v 163 ∨ v 8 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 35 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b162 : ¬ v 162 := u12x0 (d11108 v h) b26 b110 b35 b3 (neg2 b75) b79 b30 (neg2 b38) b12 b27 (neg2 b33)
  have b159 : ¬ v 159 := u11x0 (d11109 v h) b78 (neg2 b6) b8 (neg2 b44) (neg2 b70) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b7 : ¬ v 7 := u14x0 (d11111 v h) b159 b162 b34 (neg2 b163) (neg2 b88) (neg2 b44) b35 b3 (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b80 : v 80 := u4x0 (d7898 v h) b78 b79 b7
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b68 : ¬ v 68 := u4x2 (d7899 v h) b79 b78 b7
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b71 : v 71 := u5x3 h.g14.c1618 b26 b69 b30 (neg2 b80)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b160 : ¬ v 160 := u9x0 (d11112 v h) (neg2 b10) (neg2 b15) (neg2 b6) (neg2 b44) (neg2 b74) b35 (neg2 b102) (neg2 b75)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b19 : v 19 := u3x2 h.g26.c3510 (neg2 b161) (neg2 b75)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b24 : ¬ v 24 := u4x3 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19)
  have b21 : ¬ v 21 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b19)
  have b20 : ¬ v 20 := u4x1 h.g5.c434 (neg2 b19) (neg2 b43) (neg2 b44)
  exact u5x5 h.g13.c1504 b20 b21 (neg2 b74) (neg2 b75) b24

theorem d11115 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 112 ∨ ¬ v 44 ∨ v 82 ∨ v 35 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b112 : v 112 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b81 : ¬ v 81 := u3x1 h.g26.c3496 (neg2 b159) b35
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b36 : ¬ v 36 := u4x1 h.g7.c619 (neg2 b33) (neg2 b41) (neg2 b44)
  exact u3x3 h.g22.c3188 (neg2 b112) (neg2 b84) b36

theorem d11117 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 7 ∨ v 115 ∨ v 110 ∨ v 35 ∨ v 114 ∨ v 111 ∨ v 27 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  exact u4x4 (d11107 v h) (neg2 b113) (neg2 b109) (neg2 b7) (neg2 b33)

theorem d11118 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ v 110 ∨ ¬ v 44 ∨ v 82 ∨ v 35 ∨ v 111 ∨ v 27 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u3x1 h.g26.c3495 (neg2 b159) b27
  have b112 : ¬ v 112 := u6x1 (d11115 v h) (neg2 b159) (neg2 b44) b82 b35 (neg2 b33)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d11119 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 72 ∨ v 69 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  exact u5x5 h.g9.c810 b2 b69 b11 b13 b72

theorem d11120 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 36 ∨ ¬ v 84 ∨ v 68 ∨ ¬ v 74 ∨ ¬ v 102 ∨ v 39 ∨ ¬ v 75 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  exact u5x5 h.g17.c2066 b36 b37 b78 b39 (neg2 b84)

theorem d11121 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ v 8 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 35 ∨ v 114 ∨ v 69 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b112 : v 112 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b72 : ¬ v 72 := u3x1 h.g22.c3186 (neg2 b112) b8
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b1 : ¬ v 1 := u7x0 (d11119 v h) b72 b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b36 : ¬ v 36 := u4x1 h.g7.c619 (neg2 b33) (neg2 b41) (neg2 b44)
  exact u3x3 h.g22.c3188 (neg2 b112) (neg2 b84) b36

theorem d11122 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 113 ∨ ¬ v 88 ∨ ¬ v 18 ∨ v 114 ∨ v 69 ∨ ¬ v 75 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  exact u5x5 h.g17.c2193 b42 b69 b46 b47 (neg2 b88)

theorem d11123 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 8 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 35 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u11x0 (d11121 v h) b8 (neg2 b88) (neg2 b44) b35 b114 b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b113 : ¬ v 113 := u4x0 (d11107 v h) (neg2 b109) (neg2 b7) (neg2 b33)
  have b34 : ¬ v 34 := u11x0 (d11122 v h) b113 (neg2 b88) (neg2 b18) b114 b69 (neg2 b75) (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b82 : ¬ v 82 := u5x2 h.g16.c1939 b35 b73 b39 b76
  have b159 : ¬ v 159 := u8x0 (d11118 v h) b110 (neg2 b44) b82 b35 b111 b27 (neg2 b33)
  have b26 : v 26 := u13x0 (d11113 v h) b34 (neg2 b163) b8 (neg2 b88) (neg2 b44) b35 (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b162 : v 162 := u14x2 (d11111 v h) (neg2 b7) b159 b34 (neg2 b163) (neg2 b88) (neg2 b44) b35 b3 (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  have b115 : v 115 := u9x2 (d11117 v h) (neg2 b162) (neg2 b7) b110 b35 b114 b111 b27 (neg2 b33)
  exact u3x3 h.g23.c3212 (neg2 b115) (neg2 b75) b17

theorem d11124 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 265 ∨ v 35 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b112 : ¬ v 112 := u11x0 (d11121 v h) b8 (neg2 b88) (neg2 b44) b35 b114 b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b113 : ¬ v 113 := u4x0 (d11107 v h) (neg2 b109) (neg2 b7) (neg2 b33)
  have b34 : ¬ v 34 := u11x0 (d11122 v h) b113 (neg2 b88) (neg2 b18) b114 b69 (neg2 b75) (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b163 : ¬ v 163 := u11x0 (d11123 v h) b8 (neg2 b88) (neg2 b44) b35 (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b240 : v 240 := u5x4 h.g38.c4829 b27 b35 b168 (neg2 b199)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b17 : ¬ v 17 := u4x0 h.g4.c397 (neg2 b22) (neg2 b33) (neg2 b38)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b375 : v 375 := u4x3 h.g55.c7381 (neg2 b84) b373 b374
  have b36 : ¬ v 36 := u4x1 h.g7.c619 (neg2 b33) (neg2 b41) (neg2 b44)
  exact u3x3 h.g55.c7377 (neg2 b375) (neg2 b240) b36

theorem d11125 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 17 ∨ v 34 ∨ v 163 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 127 ∨ v 35 ∨ ¬ v 158 ∨ v 69 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b375 : v 375 := u4x3 h.g55.c7381 (neg2 b84) b373 b374
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b36 : ¬ v 36 := u4x1 h.g7.c619 (neg2 b33) (neg2 b41) (neg2 b44)
  have b235 : ¬ v 235 := u3x1 h.g55.c7376 (neg2 b375) b35
  have b42 : v 42 := u5x0 h.g17.c2193 b69 b46 b47 (neg2 b88)
  have b240 : ¬ v 240 := u3x1 h.g55.c7377 (neg2 b375) b36
  have b49 : v 49 := u5x3 h.g33.c4209 b17 b127 b163 b235
  have b26 : ¬ v 26 := u4x1 h.g6.c533 (neg2 b25) (neg2 b41) (neg2 b42)
  have b50 : ¬ v 50 := u4x3 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b49)
  exact u5x5 h.g36.c4597 b26 b34 (neg2 b158) b50 b240

theorem d11126 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 34 ∨ ¬ v 7 ∨ v 163 ∨ v 115 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 127 ∨ v 35 ∨ v 114 ∨ ¬ v 158 ∨ v 69 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b116 : ¬ v 116 := u14x0 (d11125 v h) b17 b34 b163 (neg2 b88) (neg2 b44) b127 b35 (neg2 b158) b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b5 : v 5 := u5x0 h.g9.c891 b73 b11 b13 b76
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d11127 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 7 ∨ v 163 ∨ v 115 ∨ ¬ v 8 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 127 ∨ v 35 ∨ v 306 ∨ v 3 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b82 : ¬ v 82 := u5x2 h.g16.c1939 b35 b73 b39 b76
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b17 : v 17 := u17x0 (d11126 v h) b34 (neg2 b7) b163 b115 (neg2 b88) (neg2 b44) b127 b35 b114 (neg2 b158) b69 (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b5 : v 5 := u5x0 h.g36.c4667 b35 b153 (neg2 b199) b225
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  exact u5x5 h.g37.c4766 b6 b35 b43 (neg2 b199) b230

theorem d11128 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 267 ∨ v 266 ∨ ¬ v 88 ∨ ¬ v 74 ∨ v 114 ∨ v 310 ∨ v 153 ∨ v 69 ∨ ¬ v 75 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b22 : ¬ v 22 := u4x1 h.g4.c403 (neg2 b18) (neg2 b34) (neg2 b38)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b113 : v 113 := u11x1 (d11122 v h) (neg2 b34) (neg2 b88) (neg2 b18) b114 b69 (neg2 b75) (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b225 : ¬ v 225 := u3x1 h.g49.c6852 (neg2 b312) b17
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d11129 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 7 ∨ v 34 ∨ v 163 ∨ v 115 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 127 ∨ v 35 ∨ v 114 ∨ ¬ v 158 ∨ v 69 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b116 : ¬ v 116 := u14x0 (d11125 v h) b17 b34 b163 (neg2 b88) (neg2 b44) b127 b35 (neg2 b158) b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b291 : v 291 := u4x3 h.g47.c6685 (neg2 b81) b289 b290
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b235 : ¬ v 235 := u3x1 h.g47.c6680 (neg2 b291) b35
  have b15 : v 15 := u4x2 (d7918 v h) b79 b7 b11
  have b5 : v 5 := u5x0 h.g9.c891 b73 b11 b13 b76
  have b49 : v 49 := u5x3 h.g33.c4209 b17 b127 b163 b235
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  exact u5x5 h.g19.c2600 b51 b73 b54 b55 b56

theorem d11130 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 115 ∨ ¬ v 8 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 127 ∨ v 35 ∨ v 310 ∨ v 306 ∨ v 3 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b34 : ¬ v 34 := u14x0 (d11128 v h) (neg2 b267) b266 (neg2 b88) (neg2 b74) b114 b310 b153 b69 (neg2 b75) (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b7 : ¬ v 7 := u16x1 (d11127 v h) b34 b163 b115 (neg2 b8) (neg2 b88) (neg2 b44) b127 b35 b306 b3 (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b17 : v 17 := u17x0 (d11129 v h) b7 b34 b163 b115 (neg2 b88) (neg2 b44) b127 b35 b114 (neg2 b158) b69 (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : ¬ v 248 := u3x1 h.g46.c6525 (neg2 b272) b30
  exact u2x2 h.g48.c6818 (neg2 b308) b248

theorem d11131 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 34 ∨ v 43 ∨ ¬ v 163 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 35 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b82 : ¬ v 82 := u5x2 h.g16.c1939 b35 b73 b39 b76
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b159 : ¬ v 159 := u8x0 (d11118 v h) b110 (neg2 b44) b82 b35 b111 b27 (neg2 b33)
  have b162 : ¬ v 162 := u12x0 (d11108 v h) b26 b110 b35 b3 (neg2 b75) b79 b30 (neg2 b38) b12 b27 (neg2 b33)
  have b7 : ¬ v 7 := u14x0 (d11111 v h) b159 b162 b34 (neg2 b163) (neg2 b88) (neg2 b44) b35 b3 (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b80 : v 80 := u4x0 (d7898 v h) b78 b79 b7
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b68 : ¬ v 68 := u4x2 (d7899 v h) b79 b78 b7
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b71 : v 71 := u5x3 h.g14.c1618 b26 b69 b30 (neg2 b80)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b160 : ¬ v 160 := u9x0 (d11112 v h) (neg2 b10) (neg2 b15) (neg2 b6) (neg2 b44) (neg2 b74) b35 (neg2 b102) (neg2 b75)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d11133 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 7 ∨ ¬ v 26 ∨ v 43 ∨ v 115 ∨ ¬ v 8 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 3 ∨ ¬ v 31 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b41 : ¬ v 41 := u4x2 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b42)
  have b4 : ¬ v 4 := u4x0 h.g3.c289 (neg2 b8) (neg2 b42) (neg2 b44)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b36 : ¬ v 36 := u4x0 h.g7.c636 (neg2 b38) (neg2 b44) (neg2 b46)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b225 : v 225 := u5x4 h.g38.c4908 b7 b36 b153 b189
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  exact u4x4 (d8512 v h) b41 b43 (neg2 b225) (neg2 b199)

theorem d11134 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 42 ∨ v 34 ∨ v 115 ∨ ¬ v 88 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b2 : v 2 := u5x4 (d10288 v h) b42 b34 b41 b3
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  exact u2x2 (d7937 v h) (neg2 b113) b1

theorem d11135 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 43 ∨ ¬ v 88 ∨ ¬ v 31 ∨ ¬ v 38 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  exact u5x5 h.g18.c2274 b43 b73 b46 b47 (neg2 b88)

theorem d11136 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 163 ∨ v 115 ∨ ¬ v 8 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 35 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b41 : ¬ v 41 := u8x0 (d11135 v h) b43 (neg2 b88) (neg2 b31) (neg2 b38) b73 (neg2 b25) (neg2 b33)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b26 : v 26 := u13x0 (d11131 v h) b34 b43 (neg2 b163) (neg2 b88) (neg2 b44) b35 (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b42 : v 42 := u6x1 (d11134 v h) b41 b34 b115 (neg2 b88) b3
  have b20 : ¬ v 20 := u4x1 h.g5.c429 (neg2 b18) (neg2 b42) (neg2 b44)
  have b7 : v 7 := u14x1 (d11133 v h) (neg2 b42) (neg2 b26) b43 b115 (neg2 b8) (neg2 b88) (neg2 b44) b3 (neg2 b31) (neg2 b38) b76 b73 (neg2 b25)
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b162 : ¬ v 162 := u9x0 (d11117 v h) (neg2 b7) b115 b110 b35 b114 b111 b27 (neg2 b33)
  exact u14x14 (d11111 v h) (neg2 b7) b159 b162 b34 (neg2 b163) (neg2 b88) (neg2 b44) b35 b3 (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)

theorem d11137 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ ¬ v 88 ∨ ¬ v 44 ∨ v 127 ∨ v 35 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b8 : v 8 := u11x0 (d11124 v h) (neg2 b88) (neg2 b44) b265 b35 (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b163 : v 163 := u15x0 (d11130 v h) b115 (neg2 b8) (neg2 b88) (neg2 b44) b127 b35 b310 b306 b3 (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b41 : ¬ v 41 := u8x0 (d11135 v h) b43 (neg2 b88) (neg2 b31) (neg2 b38) b73 (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b34 : v 34 := u13x0 (d11136 v h) (neg2 b163) b115 (neg2 b8) (neg2 b88) (neg2 b44) b35 (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b235 : ¬ v 235 := u5x4 h.g38.c4839 b27 b35 (neg2 b163) (neg2 b199)
  have b225 : ¬ v 225 := u4x2 (d8512 v h) b41 b43 (neg2 b199)
  have b189 : ¬ v 189 := u4x3 (d8014 v h) b17 b235 b41
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d11138 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 18 ∨ v 3 ∨ ¬ v 75 ∨ v 79 ∨ ¬ v 38 ∨ v 12 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b80 : ¬ v 80 := u5x4 h.g14.c1618 b26 b69 b30 b71
  have b72 : v 72 := u5x4 h.g14.c1617 b26 b69 b30 b71
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4050 (neg2 b77) b30
  have b137 : ¬ v 137 := u3x0 h.g24.c3354 (neg2 b77) b30
  have b209 : ¬ v 209 := u3x0 h.g29.c3818 (neg2 b77) b30
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d11139 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 72 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 69 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  exact u5x5 h.g20.c2842 b58 b69 b62 b63 b72

theorem d11140 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 250 ∨ v 246 ∨ ¬ v 17 ∨ v 265 ∨ v 115 ∨ ¬ v 18 ∨ v 3 ∨ v 79 ∨ ¬ v 31 ∨ ¬ v 38 ∨ v 12 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inl z))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b245 : ¬ v 245 := u3x0 h.g32.c4050 (neg2 b77) b30
  have b113 : ¬ v 113 := u4x0 (d11107 v h) (neg2 b109) (neg2 b7) (neg2 b33)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b251 : ¬ v 251 := u3x0 h.g33.c4092 (neg2 b84) b39
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b57 : ¬ v 57 := u9x0 (d11139 v h) b72 (neg2 b17) (neg2 b18) b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b334 : v 334 := u5x2 h.g51.c7058 (neg2 b71) b333 b335 b336
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  exact u2x2 h.g51.c7034 (neg2 b334) b180

theorem d11141 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 71 ∨ v 247 ∨ v 250 ∨ v 246 ∨ ¬ v 17 ∨ v 265 ∨ v 115 ∨ ¬ v 18 ∨ v 3 ∨ ¬ v 31 ∨ ¬ v 38 ∨ v 12 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11119 v h) b72 b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u9x0 (d11139 v h) b72 (neg2 b17) (neg2 b18) b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b251 : ¬ v 251 := u3x0 h.g33.c4092 (neg2 b84) b39
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b334 : v 334 := u5x2 h.g51.c7058 (neg2 b71) b333 b335 b336
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  exact u2x2 h.g51.c7034 (neg2 b334) b180

theorem d11142 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 265 ∨ ¬ v 74 ∨ v 3 ∨ ¬ v 75 ∨ v 79 ∨ ¬ v 31 ∨ ¬ v 38 ∨ v 12 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b115 : ¬ v 115 := u9x0 (d11138 v h) (neg2 b18) b3 (neg2 b75) b79 (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b80 : v 80 := u14x0 (d11140 v h) b250 b246 (neg2 b17) b265 b115 (neg2 b18) b3 b79 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b71 : v 71 := u5x3 h.g14.c1618 b26 b69 b30 (neg2 b80)
  have b72 : v 72 := u15x0 (d11141 v h) (neg2 b71) b247 b250 b246 (neg2 b17) b265 b115 (neg2 b18) b3 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d11143 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 140 ∨ v 245 ∨ v 209 ∨ v 211 ∨ v 247 ∨ v 176 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b140 : ¬ v 140 := fun z => rejected (Or.inr (Or.inl z))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d11144 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 179 ∨ v 17 ∨ v 115 ∨ ¬ v 74 ∨ v 35 ∨ v 3 ∨ ¬ v 31 ∨ ¬ v 38 ∨ v 12 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b177 : ¬ v 177 := u3x0 h.g27.c3612 (neg2 b81) b39
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b15 : v 15 := u4x2 (d7870 v h) b11 b13 b2
  have b32 : ¬ v 32 := u4x3 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25)
  have b71 : ¬ v 71 := u8x0 (d11143 v h) b140 b245 b209 b211 b247 b176 b12
  have b26 : v 26 := u5x0 h.g14.c1619 b69 b30 b71 b32
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g4.c376 (neg2 b18) (neg2 b26) (neg2 b31)
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b291 : v 291 := u4x3 h.g47.c6685 (neg2 b81) b289 b290
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b252 : ¬ v 252 := u3x1 h.g47.c6683 (neg2 b291) b39
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b311 : ¬ v 311 := u3x0 h.g49.c6849 (neg2 b216) b23
  have b225 : v 225 := u5x4 h.g43.c5805 b13 b39 b153 (neg2 b216)
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  exact u3x3 h.g49.c6852 (neg2 b312) (neg2 b225) b17

theorem d11145 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 214 ∨ v 178 ∨ v 250 ∨ v 251 ∨ v 215 ∨ v 179 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d11148 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 66 ∨ ¬ v 26 ∨ ¬ v 21 ∨ v 68 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : ¬ v 55 := u4x3 h.g6.c572 (neg2 b26) (neg2 b31) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50)
  exact u5x5 h.g19.c2472 b49 b53 b66 b55 b68

theorem d11149 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 251 ∨ v 215 ∨ ¬ v 21 ∨ v 68 ∨ v 1 ∨ v 179 ∨ ¬ v 74 ∨ v 3 ∨ ¬ v 31 ∨ ¬ v 38 ∨ v 12 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inl z))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g4.c376 (neg2 b18) (neg2 b26) (neg2 b31)
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b2 : ¬ v 2 := u4x0 h.g0.c68 (neg2 b13) (neg2 b26) (neg2 b31)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b194 : ¬ v 194 := u6x0 (d11051 v h) b274 b2 b34 b1 b153
  have b50 : ¬ v 50 := u8x0 (d11148 v h) b66 (neg2 b26) (neg2 b21) b68 (neg2 b18) (neg2 b31) (neg2 b25)
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b230 : ¬ v 230 := u5x4 h.g34.c4427 b2 b34 b153 b50
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41) (neg2 b46)

theorem d11150 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 127 ∨ v 35 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : ¬ v 17 := u11x0 (d11142 v h) b265 (neg2 b74) b3 (neg2 b75) b79 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b115 : ¬ v 115 := u9x0 (d11138 v h) (neg2 b18) b3 (neg2 b75) b79 (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b82 : ¬ v 82 := u5x2 h.g16.c1939 b35 b73 b39 b76
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b88 : ¬ v 88 := u11x1 (d11137 v h) b115 (neg2 b44) b127 b35 (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b72 : ¬ v 72 := u12x0 (d11144 v h) b179 b17 b115 (neg2 b74) b35 b3 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11119 v h) b72 b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b215 : ¬ v 215 := u3x0 h.g30.c3860 (neg2 b84) b39
  have b251 : ¬ v 251 := u3x0 h.g33.c4092 (neg2 b84) b39
  have b26 : ¬ v 26 := u14x0 (d11149 v h) b251 b215 (neg2 b21) b68 b1 b179 (neg2 b74) b3 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b159 : ¬ v 159 := u8x0 (d11118 v h) b110 (neg2 b44) b82 b35 b111 b27 (neg2 b33)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b19 : ¬ v 19 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b21)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b154 : v 154 := u8x7 (d11105 v h) b88 b155 b265 b156 b161 b160 b159
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b36 : v 36 := u5x0 h.g16.c2006 b77 b78 b79 (neg2 b84)
  exact u4x4 h.g7.c619 (neg2 b33) (neg2 b36) (neg2 b41) (neg2 b44)

theorem d11151 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 71 ∨ v 78 ∨ v 44 ∨ v 176 ∨ v 79 ∨ v 30 ∨ ¬ v 38 ∨ v 12 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b80 : v 80 := u5x4 h.g18.c2357 b44 (neg2 b85) b78 b79
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b209 : ¬ v 209 := u3x0 h.g29.c3820 (neg2 b85) b46
  have b137 : ¬ v 137 := u3x0 h.g24.c3355 (neg2 b85) b46
  have b245 : ¬ v 245 := u3x0 h.g32.c4052 (neg2 b85) b46
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d11152 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 26 ∨ v 44 ∨ v 265 ∨ ¬ v 74 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b17 : ¬ v 17 := u11x0 (d11142 v h) b265 (neg2 b74) b3 (neg2 b75) b79 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b115 : ¬ v 115 := u9x0 (d11138 v h) (neg2 b18) b3 (neg2 b75) b79 (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b19 : ¬ v 19 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b21)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b85 : ¬ v 85 := u10x0 (d11151 v h) (neg2 b71) b78 b44 b176 b79 b30 (neg2 b38) b12 (neg2 b33)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  exact u11x11 (d11122 v h) (neg2 b34) b113 (neg2 b88) (neg2 b18) b114 b69 (neg2 b75) (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)

theorem d11153 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 44 ∨ v 265 ∨ ¬ v 74 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b1 : v 1 := u11x0 (d11152 v h) b26 b44 b265 (neg2 b74) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b72 : v 72 := u7x1 (d11119 v h) (neg2 b1) b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b15 : v 15 := u4x2 (d7870 v h) b11 b13 b2
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b71 : ¬ v 71 := u8x0 (d11143 v h) b140 b245 b209 b211 b247 b176 b12
  have b32 : ¬ v 32 := u4x3 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25)
  exact u5x5 h.g14.c1619 b26 b69 b30 b71 b32

theorem d11154 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 127 ∨ v 35 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b44 : ¬ v 44 := u9x0 (d11150 v h) b127 b35 (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b26 : v 26 := u10x0 (d11153 v h) b44 b265 (neg2 b74) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b17 : ¬ v 17 := u11x0 (d11142 v h) b265 (neg2 b74) b3 (neg2 b75) b79 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b115 : ¬ v 115 := u9x0 (d11138 v h) (neg2 b18) b3 (neg2 b75) b79 (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b179 : v 179 := u12x1 (d11144 v h) (neg2 b72) b17 b115 (neg2 b74) b35 b3 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b88 : v 88 := u2x1 h.g27.c3623 (neg2 b179)
  have b14 : v 14 := u3x2 h.g27.c3625 (neg2 b179) (neg2 b72)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b4 : ¬ v 4 := u4x0 h.g2.c236 (neg2 b14) (neg2 b26) (neg2 b31)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b68 : ¬ v 68 := u5x4 h.g9.c811 b2 b69 b11 b13
  have b5 : v 5 := u5x0 h.g9.c891 b73 b11 b13 b76
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b50 : ¬ v 50 := u8x0 (d11148 v h) b66 (neg2 b26) (neg2 b21) b68 (neg2 b18) (neg2 b31) (neg2 b25)
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b41 : v 41 := u5x2 (d10718 v h) (neg2 b225) b4 b3 b2
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  exact u8x8 (d11135 v h) (neg2 b41) b43 (neg2 b88) (neg2 b31) (neg2 b38) b73 (neg2 b25) (neg2 b33)

theorem d11155 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 35 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b115 : ¬ v 115 := u9x0 (d11138 v h) (neg2 b18) b3 (neg2 b75) b79 (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : ¬ v 17 := u11x0 (d11142 v h) b265 (neg2 b74) b3 (neg2 b75) b79 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b44 : ¬ v 44 := u9x0 (d11150 v h) b127 b35 (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b26 : v 26 := u10x0 (d11153 v h) b44 b265 (neg2 b74) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b72 : ¬ v 72 := u9x0 (d11154 v h) b127 b35 (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11119 v h) b72 b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b179 : ¬ v 179 := u3x0 h.g27.c3628 (neg2 b84) b39
  have b215 : ¬ v 215 := u3x0 h.g30.c3860 (neg2 b84) b39
  have b251 : ¬ v 251 := u3x0 h.g33.c4092 (neg2 b84) b39
  exact u14x14 (d11149 v h) (neg2 b26) b251 b215 (neg2 b21) b68 b1 b179 (neg2 b74) b3 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)

theorem d11156 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 26 ∨ v 115 ∨ ¬ v 74 ∨ v 3 ∨ ¬ v 75 ∨ ¬ v 31 ∨ ¬ v 38 ∨ v 12 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b179 : ¬ v 179 := u3x0 h.g27.c3628 (neg2 b84) b39
  have b215 : ¬ v 215 := u3x0 h.g30.c3860 (neg2 b84) b39
  have b251 : ¬ v 251 := u3x0 h.g33.c4092 (neg2 b84) b39
  exact u14x14 (d11149 v h) (neg2 b26) b251 b215 (neg2 b21) b68 b1 b179 (neg2 b74) b3 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)

theorem d11157 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 5 ∨ v 115 ∨ ¬ v 74 ∨ v 35 ∨ v 3 ∨ ¬ v 75 ∨ ¬ v 31 ∨ ¬ v 38 ∨ v 12 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  have b1 : v 1 := u11x0 (d11156 v h) (neg2 b26) b115 (neg2 b74) b3 (neg2 b75) (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b72 : v 72 := u7x1 (d11119 v h) (neg2 b1) b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b68 : ¬ v 68 := u5x4 h.g9.c811 b2 b69 b11 b13
  have b179 : v 179 := u12x1 (d11144 v h) (neg2 b72) b17 b115 (neg2 b74) b35 b3 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b50 : ¬ v 50 := u8x0 (d11148 v h) b66 (neg2 b26) (neg2 b21) b68 (neg2 b18) (neg2 b31) (neg2 b25)
  have b88 : v 88 := u2x1 h.g27.c3623 (neg2 b179)
  have b14 : v 14 := u3x2 h.g27.c3625 (neg2 b179) (neg2 b72)
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b4 : ¬ v 4 := u4x0 h.g2.c236 (neg2 b14) (neg2 b26) (neg2 b31)
  have b41 : v 41 := u5x2 (d10718 v h) (neg2 b225) b4 b3 b2
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  exact u8x8 (d11135 v h) (neg2 b41) b43 (neg2 b88) (neg2 b31) (neg2 b38) b73 (neg2 b25) (neg2 b33)

theorem d11158 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 26 ∨ v 115 ∨ v 3 ∨ ¬ v 31 ∨ ¬ v 38 ∨ v 12 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b15 : v 15 := u4x2 (d7870 v h) b11 b13 b2
  have b71 : ¬ v 71 := u8x0 (d11143 v h) b140 b245 b209 b211 b247 b176 b12
  have b32 : ¬ v 32 := u4x3 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25)
  exact u5x5 h.g14.c1619 b26 b69 b30 b71 b32

theorem d11159 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 13 ∨ ¬ v 116 ∨ v 26 ∨ v 35 ∨ v 3 ∨ ¬ v 31 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b225 : v 225 := u5x4 h.g42.c5802 b13 b39 b153 b189
  have b63 : v 63 := u5x4 h.g42.c5804 b13 b39 b153 b189
  have b57 : v 57 := u10x2 (d11040 v h) (neg2 b116) b26 (neg2 b225) b3 b35 b76 b73 (neg2 b25) (neg2 b33)
  exact u4x4 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57) (neg2 b63)

theorem d11160 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 274 ∨ ¬ v 116 ∨ v 187 ∨ v 1 ∨ v 26 ∨ v 35 ∨ v 3 ∨ ¬ v 31 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b189 : v 189 := u11x0 (d11159 v h) b13 (neg2 b116) b26 b35 b3 (neg2 b31) b76 b73 (neg2 b25) (neg2 b33)
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b275 : ¬ v 275 := u3x0 h.g46.c6546 (neg2 b189) b1
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b225 : ¬ v 225 := u4x1 (d8250 v h) b1 b275 b274
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b55 : v 55 := u5x3 h.g43.c5808 b13 b39 b153 b225
  exact u4x4 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49) (neg2 b55)

theorem d11161 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 14 ∨ ¬ v 71 ∨ v 306 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b336 : v 336 := u5x4 h.g51.c7058 (neg2 b71) b333 b334 b335
  have b252 : ¬ v 252 := u3x1 h.g49.c6824 (neg2 b308) b14
  exact u2x2 h.g51.c7050 (neg2 b336) b252

theorem d11162 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ v 189 ∨ v 66 ∨ v 2 ∨ v 9 ∨ v 68 ∨ ¬ v 18 ∨ v 153 ∨ ¬ v 75 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : ¬ v 225 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b21 : ¬ v 21 := u4x1 h.g4.c402 (neg2 b18) (neg2 b34) (neg2 b37)
  exact u5x5 h.g12.c1331 b17 b21 b66 (neg2 b75) b68

theorem d11163 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 35 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b115 : ¬ v 115 := u9x0 (d11138 v h) (neg2 b18) b3 (neg2 b75) b79 (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b127 : v 127 := u8x0 (d11155 v h) b35 (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b26 : ¬ v 26 := u13x0 (d11157 v h) (neg2 b5) b115 (neg2 b74) b35 b3 (neg2 b75) (neg2 b31) (neg2 b38) b12 b73 (neg2 b25) (neg2 b33)
  have b72 : ¬ v 72 := u9x0 (d11158 v h) b26 b115 b3 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11119 v h) b72 b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b13 : v 13 := u13x0 (d11160 v h) b274 (neg2 b116) b187 b1 b26 b35 b3 (neg2 b31) b76 b73 (neg2 b25) (neg2 b33)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b189 : ¬ v 189 := u5x0 (d11161 v h) b14 (neg2 b71) b306 b3
  have b225 : v 225 := u10x0 (d11162 v h) b189 b66 b2 b9 b68 (neg2 b18) b153 (neg2 b75) (neg2 b33)
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : ¬ v 212 := u3x1 h.g51.c7048 (neg2 b335) b12
  exact u2x2 h.g48.c6810 (neg2 b307) b212

theorem d11164 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 334 ∨ ¬ v 71 ∨ v 3 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : ¬ v 212 := u3x1 h.g51.c7048 (neg2 b335) b12
  exact u2x2 h.g48.c6810 (neg2 b307) b212

theorem d11165 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ v 309 ∨ v 19 ∨ ¬ v 74 ∨ v 310 ∨ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b272 : v 272 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b248 : ¬ v 248 := u3x1 h.g46.c6525 (neg2 b272) b30
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  exact u5x5 h.g49.c6859 (neg2 b74) b309 b310 b311 b312

theorem d11166 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b115 : ¬ v 115 := u9x0 (d11138 v h) (neg2 b18) b3 (neg2 b75) b79 (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b127 : v 127 := u8x0 (d11155 v h) b35 (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b26 : ¬ v 26 := u13x0 (d11157 v h) (neg2 b5) b115 (neg2 b74) b35 b3 (neg2 b75) (neg2 b31) (neg2 b38) b12 b73 (neg2 b25) (neg2 b33)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b72 : ¬ v 72 := u9x0 (d11158 v h) b26 b115 b3 (neg2 b31) (neg2 b38) b12 (neg2 b25) (neg2 b33)
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b2 : v 2 := u8x0 (d11163 v h) b35 (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b272 : ¬ v 272 := u6x0 (d11165 v h) b309 b19 (neg2 b74) b310 b30
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b212 : ¬ v 212 := u3x1 h.g46.c6517 (neg2 b271) b30
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b43 : v 43 := u5x0 h.g18.c2273 b73 b46 b47 b76
  have b42 : v 42 := u5x0 h.g17.c2192 b69 b46 b47 b72
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d11173 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 18 ∨ v 11 ∨ v 176 ∨ v 69 ∨ ¬ v 75 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b72 : v 72 := u5x4 h.g12.c1376 b18 b69 b22 (neg2 b75)
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d11177 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 35 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d11178 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 35 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  exact u5x5 h.g19.c2598 b51 b73 b54 b55 b76

theorem d11179 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 35 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b59 : v 59 := u8x3 (d11047 v h) (neg2 b57) (neg2 b31) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  exact u4x4 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57) (neg2 b59)

theorem d11180 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 12 ∨ ¬ v 33 ∨ v 76 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u7x0 (d11106 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u7x0 (d11166 v h) (neg2 b38) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b41 : ¬ v 41 := u7x0 (d11177 v h) (neg2 b35) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b49 : ¬ v 49 := u7x0 (d11178 v h) (neg2 b35) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u7x0 (d11179 v h) (neg2 b35) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  exact u4x4 (d7992 v h) b3 b57 b41 b49

theorem d11181 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 72 ∨ ¬ v 194 ∨ v 3 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b363 : ¬ v 363 := u3x0 h.g54.c7276 (neg2 b194) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b364 : v 364 := u5x4 h.g54.c7290 (neg2 b72) b361 b362 b363
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : ¬ v 248 := u3x1 h.g54.c7288 (neg2 b364) b12
  exact u2x2 h.g48.c6818 (neg2 b308) b248

theorem d11182 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 30 ∨ ¬ v 31 ∨ ¬ v 58 ∨ ¬ v 194 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b34 : ¬ v 34 := u4x0 h.g8.c680 (neg2 b35) (neg2 b58) (neg2 b59)
  have b40 : v 40 := u5x4 h.g15.c1869 b34 b69 b38 b39
  have b72 : v 72 := u5x4 h.g15.c1867 b34 b69 b38 b39
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b4 : v 4 := u5x0 (d11181 v h) (neg2 b72) (neg2 b194) b3 b12
  have b6 : ¬ v 6 := u4x1 h.g4.c344 (neg2 b4) (neg2 b58) (neg2 b59)
  have b71 : ¬ v 71 := u5x3 h.g10.c1132 b6 b73 b12 b76
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b26 : v 26 := u5x0 h.g14.c1619 b69 b30 b71 b32
  exact u4x4 h.g2.c236 (neg2 b4) (neg2 b14) (neg2 b26) (neg2 b31)

theorem d11183 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 4 ∨ ¬ v 18 ∨ v 55 ∨ v 39 ∨ ¬ v 58 ∨ ¬ v 262 ∨ v 12 ∨ v 76 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b23 : ¬ v 23 := u4x3 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b18)
  have b63 : ¬ v 63 := u4x3 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b58)
  exact u5x5 h.g43.c5972 b23 b39 b163 b55 b63

theorem d11184 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 32 ∨ v 34 ∨ ¬ v 4 ∨ v 224 ∨ v 59 ∨ v 30 ∨ ¬ v 54 ∨ v 55 ∨ v 39 ∨ ¬ v 31 ∨ ¬ v 58 ∨ v 221 ∨ v 3 ∨ v 76 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : ¬ v 26 := u4x2 h.g2.c236 (neg2 b4) (neg2 b14) (neg2 b31)
  have b63 : ¬ v 63 := u4x3 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b58)
  have b71 : v 71 := u5x3 h.g14.c1619 b26 b69 b30 b32
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  have b13 : v 13 := u5x0 h.g43.c5810 b39 b153 b55 b63
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b50 : ¬ v 50 := u4x0 h.g9.c767 (neg2 b54) (neg2 b58) (neg2 b62)
  have b2 : ¬ v 2 := u4x0 h.g0.c12 (neg2 b13) (neg2 b4) (neg2 b14)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  exact u5x5 h.g35.c4435 b2 b34 (neg2 b158) b50 b225

theorem d11185 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 214 ∨ v 30 ∨ ¬ v 18 ∨ ¬ v 54 ∨ v 55 ∨ ¬ v 31 ∨ ¬ v 58 ∨ ¬ v 194 ∨ v 93 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b59 : ¬ v 59 := u12x0 (d11182 v h) b30 (neg2 b31) (neg2 b58) (neg2 b194) (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b4 : v 4 := u5x0 (d11181 v h) (neg2 b72) (neg2 b194) b3 b12
  have b6 : v 6 := u10x0 (d11183 v h) (neg2 b4) (neg2 b18) b55 b39 (neg2 b58) (neg2 b262) b12 b76 b73
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b346 : ¬ v 346 := u3x0 h.g52.c7135 (neg2 b194) b34
  have b40 : v 40 := u5x4 h.g15.c1869 b34 b69 b38 b39
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b14 : ¬ v 14 := u16x0 (d11184 v h) b32 b34 (neg2 b4) b224 b59 b30 (neg2 b54) b55 b39 (neg2 b31) (neg2 b58) b221 b3 b76 b73
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b1 : ¬ v 1 := u4x0 h.g0.c62 (neg2 b13) (neg2 b25) (neg2 b31)
  have b347 : ¬ v 347 := u2x0 h.g52.c7141 b252
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d11186 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 41 ∨ v 57 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b74 : v 74 := u5x2 h.g19.c2580 b51 b73 b55 b76
  have b54 : v 54 := u5x2 h.g19.c2598 b51 b73 b55 b76
  have b90 : ¬ v 90 := u5x2 h.g19.c2589 b51 b73 b55 b76
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b30 : ¬ v 30 := u4x1 h.g6.c565 (neg2 b25) (neg2 b49) (neg2 b54)
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b72 : ¬ v 72 := u17x0 (d11185 v h) b214 b30 (neg2 b18) (neg2 b54) b55 (neg2 b31) (neg2 b58) (neg2 b194) b93 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b34 : v 34 := u5x0 h.g15.c1867 b69 b38 b39 b72
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b34) (neg2 b35)
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b335 : ¬ v 335 := u3x0 h.g51.c7044 (neg2 b194) b4
  have b248 : v 248 := u2x1 h.g49.c6851 (neg2 b312)
  have b336 : v 336 := u5x4 h.g51.c7058 (neg2 b71) b333 b334 b335
  exact u3x3 h.g51.c7056 (neg2 b336) (neg2 b248) b12

theorem d11187 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 54 ∨ ¬ v 74 ∨ v 41 ∨ v 57 ∨ ¬ v 35 ∨ v 3 ∨ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b55 : v 55 := u5x3 h.g19.c2598 b51 b73 b54 b76
  have b39 : ¬ v 39 := u4x1 h.g7.c650 (neg2 b33) (neg2 b49) (neg2 b55)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b34 : v 34 := u5x0 h.g15.c1867 b69 b38 b39 b72
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b34) (neg2 b35)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b71 : v 71 := u5x3 h.g19.c2511 b50 b69 b54 b72
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b248 : v 248 := u2x1 h.g49.c6851 (neg2 b312)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b335 : ¬ v 335 := u3x0 h.g51.c7044 (neg2 b194) b4
  have b336 : ¬ v 336 := u3x0 h.g51.c7056 (neg2 b248) b12
  exact u5x5 h.g51.c7058 (neg2 b71) b333 b334 b335 b336

theorem d11188 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 34 ∨ v 224 ∨ v 116 ∨ ¬ v 194 ∨ v 221 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b2 : v 2 := u5x0 h.g35.c4432 b34 (neg2 b158) (neg2 b194) b225
  exact u2x2 (d9839 v h) (neg2 b2) (neg2 b1)

theorem d11189 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 224 ∨ v 116 ∨ ¬ v 55 ∨ ¬ v 75 ∨ ¬ v 18 ∨ v 54 ∨ ¬ v 58 ∨ v 189 ∨ ¬ v 194 ∨ ¬ v 49 ∨ v 221 ∨ v 3 ∨ v 38 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b39 : ¬ v 39 := u4x1 h.g7.c650 (neg2 b33) (neg2 b49) (neg2 b55)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b40 : v 40 := u5x4 h.g15.c1869 b34 b69 b38 b39
  have b56 : ¬ v 56 := u4x3 h.g7.c651 (neg2 b33) (neg2 b40) (neg2 b49)
  have b71 : ¬ v 71 := u7x0 (d11188 v h) b34 b224 b116 (neg2 b194) b221 b3
  have b50 : v 50 := u5x0 h.g19.c2513 b69 b54 b71 b56
  have b17 : ¬ v 17 := u4x0 h.g5.c449 (neg2 b18) (neg2 b49) (neg2 b50)
  have b63 : ¬ v 63 := u4x3 h.g9.c768 (neg2 b50) (neg2 b55) (neg2 b58)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b13 : v 13 := u5x0 h.g42.c5804 b39 b153 b189 b63
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b2 : ¬ v 2 := u4x0 h.g1.c152 (neg2 b13) (neg2 b50) (neg2 b55)
  exact u5x5 h.g35.c4432 b2 b34 (neg2 b158) (neg2 b194) b225

theorem d11190 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 57 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b189 : ¬ v 189 := u4x3 (d7989 v h) b3 b57 b41
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b31 : ¬ v 31 := u10x0 (d11186 v h) b41 b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b75 : v 75 := u5x3 h.g19.c2592 b51 b73 b54 b76
  have b55 : v 55 := u5x3 h.g19.c2598 b51 b73 b54 b76
  have b72 : v 72 := u12x0 (d11187 v h) b54 (neg2 b74) b41 b57 (neg2 b35) b3 b38 b12 b76 b73 (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b4 : v 4 := u5x0 (d11181 v h) (neg2 b72) (neg2 b194) b3 b12
  have b34 : v 34 := u15x0 (d11189 v h) b224 b116 (neg2 b55) (neg2 b75) (neg2 b18) b54 (neg2 b58) b189 (neg2 b194) (neg2 b49) b221 b3 b38 (neg2 b33)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b6 : ¬ v 6 := u4x1 h.g3.c260 (neg2 b4) (neg2 b34) (neg2 b35)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b5 : v 5 := u6x5 (d8516 v h) (neg2 b70) b6 b198 b51 (neg2 b199)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : ¬ v 1 := u4x0 h.g1.c86 (neg2 b5) (neg2 b33) (neg2 b35)
  exact u2x2 (d7937 v h) (neg2 b113) b1

theorem d11191 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 234 ∨ v 6 ∨ ¬ v 4 ∨ v 224 ∨ ¬ v 58 ∨ v 57 ∨ ¬ v 35 ∨ v 3 ∨ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b63 : ¬ v 63 := u4x3 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b58)
  have b232 : ¬ v 232 := u3x0 h.g31.c3965 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b59 : ¬ v 59 := u4x3 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b74 : v 74 := u5x2 h.g21.c2905 b59 b73 b63 b76
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b22 : ¬ v 22 := u4x1 h.g5.c487 (neg2 b18) (neg2 b58) (neg2 b62)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b55 : v 55 := u10x3 (d11183 v h) b6 (neg2 b4) (neg2 b18) b39 (neg2 b58) (neg2 b262) b12 b76 b73
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b189 : ¬ v 189 := u4x0 (d7998 v h) b17 b57 b163
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b54 : v 54 := u5x3 h.g42.c5645 b22 b38 b163 b235
  exact u4x4 h.g2.c166 (neg2 b11) (neg2 b13) (neg2 b54) (neg2 b55)

theorem d11192 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 54 ∨ v 163 ∨ ¬ v 75 ∨ ¬ v 72 ∨ v 57 ∨ v 3 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b189 : ¬ v 189 := u4x0 (d7998 v h) b17 b57 b163
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  exact u4x4 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49) (neg2 b54)

theorem d11193 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 17 ∨ v 48 ∨ v 32 ∨ v 71 ∨ ¬ v 41 ∨ v 69 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b30 : v 30 := u5x2 h.g14.c1619 b26 b69 b71 b32
  have b46 : v 46 := u5x2 h.g17.c2188 b42 b69 b71 b48
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d11194 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 48 ∨ v 32 ∨ v 34 ∨ v 234 ∨ v 232 ∨ v 163 ∨ ¬ v 75 ∨ v 71 ∨ ¬ v 194 ∨ ¬ v 41 ∨ v 231 ∨ ¬ v 35 ∨ v 69 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b18 : ¬ v 18 := u8x0 (d11193 v h) (neg2 b17) b48 b32 b71 (neg2 b41) b69 (neg2 b25)
  exact u5x5 h.g35.c4504 b18 b34 b163 (neg2 b194) b235

theorem d11195 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 72 ∨ ¬ v 194 ∨ v 57 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : v 4 := u5x0 (d11181 v h) (neg2 b72) (neg2 b194) b3 b12
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b41 : v 41 := u9x0 (d11190 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b71 : ¬ v 71 := u5x3 h.g10.c1132 b6 b73 b12 b76
  have b75 : v 75 := u5x3 h.g10.c1129 b6 b73 b12 b76
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b232 : ¬ v 232 := u3x0 h.g31.c3965 (neg2 b70) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b34 : ¬ v 34 := u14x0 (d11191 v h) b234 b6 (neg2 b4) b224 (neg2 b58) b57 (neg2 b35) b3 b38 b12 b76 b73 (neg2 b33)
  have b40 : v 40 := u5x4 h.g15.c1863 b34 b69 b38 b71
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b48 : ¬ v 48 := u4x3 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41)
  have b17 : ¬ v 17 := u16x0 (d11194 v h) b48 b32 b34 b234 b232 b163 (neg2 b75) b71 (neg2 b194) (neg2 b41) b231 (neg2 b35) b69 (neg2 b25) (neg2 b33)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b189 : ¬ v 189 := u4x0 (d7998 v h) b17 b57 b163
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b54 : ¬ v 54 := u8x1 (d11192 v h) b17 b163 (neg2 b75) (neg2 b72) b57 b3 b38
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b55 : v 55 := u5x3 h.g19.c2598 b51 b73 b54 b76
  have b18 : v 18 := u3x2 h.g45.c6481 (neg2 b267) (neg2 b194)
  exact u15x15 (d11189 v h) b34 b224 b116 (neg2 b55) (neg2 b75) (neg2 b18) b54 (neg2 b58) b189 (neg2 b194) (neg2 b49) b221 b3 b38 (neg2 b33)

theorem d11196 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 380 ∨ v 32 ∨ v 71 ∨ v 34 ∨ ¬ v 4 ∨ ¬ v 72 ∨ ¬ v 58 ∨ ¬ v 194 ∨ ¬ v 41 ∨ v 324 ∨ ¬ v 262 ∨ v 69 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b26 : v 26 := u5x0 h.g14.c1619 b69 b30 b71 b32
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b63 : ¬ v 63 := u4x3 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58)
  have b14 : ¬ v 14 := u4x1 h.g2.c236 (neg2 b4) (neg2 b26) (neg2 b31)
  have b55 : v 55 := u5x3 h.g43.c5909 b14 b39 b47 b63
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  have b49 : ¬ v 49 := u4x2 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b55)
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b2 : ¬ v 2 := u4x0 h.g0.c68 (neg2 b13) (neg2 b26) (neg2 b31)
  exact u5x5 h.g35.c4432 b2 b34 (neg2 b158) (neg2 b194) b225

theorem d11197 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 194 ∨ v 57 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b41 : v 41 := u9x0 (d11190 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b4 : v 4 := u5x0 (d11181 v h) (neg2 b72) (neg2 b194) b3 b12
  have b6 : v 6 := u11x0 (d11195 v h) (neg2 b72) (neg2 b194) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b290 : ¬ v 290 := u3x0 h.g47.c6671 (neg2 b194) b34
  have b374 : ¬ v 374 := u3x0 h.g55.c7367 (neg2 b194) b34
  have b346 : ¬ v 346 := u3x0 h.g52.c7135 (neg2 b194) b34
  have b71 : ¬ v 71 := u7x0 (d11188 v h) b34 b224 b116 (neg2 b194) b221 b3
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b40 : v 40 := u5x4 h.g15.c1863 b34 b69 b38 b71
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b48 : ¬ v 48 := u4x3 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b30 : v 30 := u17x0 (d11196 v h) b380 b32 b71 b34 (neg2 b4) (neg2 b72) (neg2 b58) (neg2 b194) (neg2 b41) b324 (neg2 b262) b69 b76 b73 (neg2 b25) (neg2 b33)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b75 : v 75 := u5x3 h.g18.c2267 b43 b73 b46 b76
  have b212 : ¬ v 212 := u5x3 h.g42.c5579 b12 b38 b46 b230
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b42 : v 42 := u5x0 h.g17.c2188 b69 b46 b71 b48
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b63 : ¬ v 63 := u4x3 h.g8.c740 (neg2 b42) (neg2 b47) (neg2 b58)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b22 : ¬ v 22 := u4x1 h.g5.c487 (neg2 b18) (neg2 b58) (neg2 b62)
  have b246 : v 246 := u4x2 h.g32.c4070 (neg2 b248) b245 b247
  exact u3x3 h.g32.c4057 (neg2 b246) (neg2 b75) b22

theorem d11198 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 72 ∨ ¬ v 41 ∨ v 69 ∨ v 38 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : v 34 := u5x0 h.g15.c1861 b69 b38 b71 b72
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d11199 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 71 ∨ ¬ v 194 ∨ v 3 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b335 : ¬ v 335 := u3x0 h.g51.c7044 (neg2 b194) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b336 : v 336 := u5x4 h.g51.c7058 (neg2 b71) b333 b334 b335
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : ¬ v 248 := u3x1 h.g51.c7056 (neg2 b336) b12
  exact u2x2 h.g48.c6818 (neg2 b308) b248

theorem d11200 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 43 ∨ ¬ v 41 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d11201 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 57 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : v 41 := u9x0 (d11190 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b39 : ¬ v 39 := u7x0 (d11200 v h) b43 (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b72 : ¬ v 72 := u10x0 (d11197 v h) (neg2 b194) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b71 : v 71 := u7x0 (d11198 v h) b72 (neg2 b41) b69 b38 (neg2 b25) (neg2 b33)
  have b4 : v 4 := u5x0 (d11199 v h) (neg2 b71) (neg2 b194) b3 b12
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  exact u5x5 h.g15.c1867 b34 b69 b38 b39 b72

theorem d11202 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 4 ∨ ¬ v 71 ∨ v 3 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b336 : ¬ v 336 := u3x0 h.g51.c7052 (neg2 b230) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  exact u3x3 h.g51.c7048 (neg2 b335) (neg2 b212) b12

theorem d11203 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ v 272 ∨ ¬ v 14 ∨ v 30 ∨ ¬ v 46 ∨ v 230 ∨ v 225 ∨ v 26 ∨ v 194 ∨ v 39 ∨ v 3 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b271 : ¬ v 271 := u3x0 h.g46.c6517 (neg2 b212) b30
  have b11 : v 11 := u5x0 h.g41.c5480 b38 b153 (neg2 b212) b225
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b122 : ¬ v 122 := u3x1 h.g45.c6498 (neg2 b269) b26
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b8 : ¬ v 8 := u4x2 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b14)
  exact u5x5 h.g38.c4953 b8 b122 b44 b194 b230

theorem d11204 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 57 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b194 : ¬ v 194 := u9x0 (d11201 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b41 : v 41 := u9x0 (d11190 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b39 : ¬ v 39 := u7x0 (d11200 v h) b43 (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b71 : v 71 := u7x0 (d11198 v h) b72 (neg2 b41) b69 b38 (neg2 b25) (neg2 b33)
  have b34 : v 34 := u5x0 h.g15.c1867 b69 b38 b39 b72
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b225 : ¬ v 225 := u5x0 (d11164 v h) b334 (neg2 b71) b3 b12
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b46 : v 46 := u5x2 h.g42.c5576 b12 b38 b194 b230
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b74 : v 74 := u5x2 h.g18.c2255 b43 b73 b47 b76
  have b14 : v 14 := u5x0 h.g43.c5901 b39 b47 b194 b230
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b34) (neg2 b35)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b272 : ¬ v 272 := u6x0 (d11165 v h) b309 b19 (neg2 b74) b310 b30
  have b307 : ¬ v 307 := u12x0 (d11203 v h) b272 (neg2 b14) b30 (neg2 b46) b230 b225 b26 b194 b39 b3 b38
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b247 : v 247 := u4x3 h.g32.c4070 (neg2 b248) b245 b246
  have b96 : v 96 := u2x1 h.g32.c4062 (neg2 b247)
  have b80 : ¬ v 80 := u3x1 h.g32.c4066 (neg2 b247) b30
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  exact u4x4 (d11107 v h) (neg2 b113) (neg2 b109) (neg2 b7) (neg2 b33)

theorem d11205 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 155 ∨ ¬ v 34 ∨ ¬ v 72 ∨ ¬ v 35 ∨ v 3 ∨ v 76 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  exact u2x2 (d7946 v h) (neg2 b154) b2

theorem d11206 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ v 157 ∨ v 155 ∨ v 110 ∨ v 26 ∨ v 43 ∨ ¬ v 158 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  exact u4x4 (d11107 v h) (neg2 b113) (neg2 b109) (neg2 b7) (neg2 b33)

theorem d11207 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 71 ∨ v 155 ∨ v 26 ∨ ¬ v 72 ∨ v 194 ∨ v 43 ∨ ¬ v 41 ∨ v 57 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b113 : ¬ v 113 := u8x0 (d11206 v h) b157 b155 b110 b26 b43 (neg2 b158) (neg2 b33)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b246 : ¬ v 246 := u3x0 h.g32.c4059 (neg2 b83) b38
  have b210 : ¬ v 210 := u3x0 h.g29.c3827 (neg2 b83) b38
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b46 : v 46 := u5x2 h.g42.c5576 b12 b38 b194 b230
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b80 : ¬ v 80 := u5x4 h.g14.c1618 b26 b69 b30 b71
  have b209 : v 209 := u4x1 h.g30.c3838 (neg2 b212) b210 b211
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  exact u3x3 h.g29.c3818 (neg2 b209) (neg2 b77) b30

theorem d11208 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 189 ∨ v 156 ∨ v 58 ∨ ¬ v 14 ∨ ¬ v 4 ∨ v 155 ∨ v 224 ∨ v 39 ∨ v 93 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b2 : ¬ v 2 := u4x0 h.g0.c12 (neg2 b13) (neg2 b4) (neg2 b14)
  exact u2x2 (d7946 v h) (neg2 b154) b2

theorem d11209 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 57 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b72 : v 72 := u9x0 (d11204 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b194 : ¬ v 194 := u9x0 (d11201 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b41 : v 41 := u9x0 (d11190 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b39 : ¬ v 39 := u7x0 (d11200 v h) b43 (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b71 : ¬ v 71 := u8x0 (d11205 v h) b155 (neg2 b34) (neg2 b72) (neg2 b35) b3 b76 b73
  have b4 : v 4 := u15x0 (d11207 v h) b71 b155 b26 (neg2 b72) b194 b43 (neg2 b41) b57 b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g3.c260 (neg2 b4) (neg2 b34) (neg2 b35)
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b58 : ¬ v 58 := u14x5 (d11191 v h) (neg2 b34) b234 b6 (neg2 b4) b224 b57 (neg2 b35) b3 b38 b12 b76 b73 (neg2 b33)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b95 : v 95 := u11x0 (d11208 v h) b189 b156 b58 (neg2 b14) (neg2 b4) b155 b224 b39 b93 b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3216 (neg2 b95) b57
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b157 : v 157 := u8x1 (d11206 v h) (neg2 b113) b155 b110 b26 b43 (neg2 b158) (neg2 b33)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  exact u4x4 (d11107 v h) (neg2 b113) (neg2 b109) (neg2 b7) (neg2 b33)

theorem d11210 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 275 ∨ v 15 ∨ ¬ v 1 ∨ v 48 ∨ v 135 ∨ v 133 ∨ ¬ v 40 ∨ v 34 ∨ v 194 ∨ v 43 ∨ ¬ v 35 ∨ ¬ v 262 ∨ v 12 ∨ v 76 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b16 : v 16 := u5x0 h.g44.c6173 b122 b48 b194 (neg2 b256)
  have b276 : ¬ v 276 := u3x0 h.g46.c6560 (neg2 b256) b15
  have b6 : ¬ v 6 := u4x0 h.g3.c270 (neg2 b16) (neg2 b35) (neg2 b40)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b75 : v 75 := u5x3 h.g10.c1129 b6 b73 b12 b76
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : v 189 := u5x3 h.g35.c4430 b2 b34 (neg2 b158) (neg2 b230)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  exact u3x3 h.g24.c3336 (neg2 b134) (neg2 b75) b21

theorem d11211 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 68 ∨ ¬ v 199 ∨ v 2 ∨ ¬ v 4 ∨ ¬ v 72 ∨ v 43 ∨ v 57 ∨ v 3 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b10 : v 10 := u5x1 h.g10.c1094 b3 (neg2 b70) b67 (neg2 b72)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  exact u4x4 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59) (neg2 b61)

theorem d11212 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ ¬ v 4 ∨ v 57 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : v 41 := u9x0 (d11190 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b39 : ¬ v 39 := u7x0 (d11200 v h) b43 (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b34 : ¬ v 34 := u9x0 (d11209 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b40 : v 40 := u5x4 h.g15.c1869 b34 b69 b38 b39
  have b48 : ¬ v 48 := u4x3 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41)
  have b84 : ¬ v 84 := u5x4 h.g15.c1868 b34 b69 b38 b39
  have b135 : ¬ v 135 := u2x0 h.g24.c3341 b84
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b133 : ¬ v 133 := u2x0 h.g24.c3325 b82
  have b72 : v 72 := u9x0 (d11204 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b194 : ¬ v 194 := u9x0 (d11201 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b154 : ¬ v 154 := u3x0 h.g25.c3463 (neg2 b81) b34
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b358 : ¬ v 358 := u3x0 h.g53.c7235 (neg2 b158) b2
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b376 : ¬ v 376 := u2x0 h.g55.c7382 b148
  have b256 : ¬ v 256 := u16x0 (d11210 v h) b275 b15 (neg2 b1) b48 b135 b133 (neg2 b40) b34 b194 b43 (neg2 b35) (neg2 b262) b12 b76 b73
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b378 : ¬ v 378 := u2x0 h.g55.c7398 b256
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : ¬ v 156 := u10x0 (d11211 v h) b68 (neg2 b199) b2 (neg2 b4) (neg2 b72) b43 b57 b3 b105
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b47 : v 47 := u5x3 h.g18.c2264 b43 b73 (neg2 b86) b76
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b11 : v 11 := u5x2 h.g9.c891 b5 b73 b13 b76
  exact u4x4 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25) (neg2 b30)

theorem d11213 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 57 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u9x0 (d11209 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b72 : v 72 := u9x0 (d11204 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b41 : v 41 := u9x0 (d11190 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b39 : ¬ v 39 := u7x0 (d11200 v h) b43 (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b113 : ¬ v 113 := u10x0 (d11212 v h) (neg2 b4) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b246 : ¬ v 246 := u3x0 h.g32.c4059 (neg2 b83) b38
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b346 : ¬ v 346 := u3x0 h.g52.c7139 (neg2 b212) b38
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b347 : v 347 := u4x3 h.g52.c7149 (neg2 b83) b345 b346
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b252 : v 252 := u2x1 h.g52.c7141 (neg2 b347)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  exact u4x4 h.g33.c4095 (neg2 b252) b249 b250 b251

theorem d11214 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 4 ∨ v 34 ∨ ¬ v 72 ∨ v 194 ∨ v 43 ∨ ¬ v 41 ∨ v 57 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b39 : ¬ v 39 := u7x0 (d11200 v h) b43 (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b246 : ¬ v 246 := u3x0 h.g32.c4059 (neg2 b83) b38
  have b26 : v 26 := u15x3 (d11207 v h) b4 b71 b155 (neg2 b72) b194 b43 (neg2 b41) b57 b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b46 : v 46 := u5x2 h.g42.c5576 b12 b38 b194 b230
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d11215 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b41 : v 41 := u9x0 (d11190 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b39 : ¬ v 39 := u7x0 (d11200 v h) b43 (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b194 : ¬ v 194 := u9x0 (d11201 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b72 : v 72 := u9x0 (d11204 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b34 : ¬ v 34 := u9x0 (d11209 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b40 : v 40 := u5x4 h.g15.c1869 b34 b69 b38 b39
  have b48 : ¬ v 48 := u4x3 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41)
  have b4 : ¬ v 4 := u9x0 (d11213 v h) b57 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b2 : ¬ v 2 := u14x0 (d11214 v h) b4 b34 (neg2 b72) b194 b43 (neg2 b41) b57 b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b26 : v 26 := u15x3 (d11207 v h) b4 b71 b155 (neg2 b72) b194 b43 (neg2 b41) b57 b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d11216 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 71 ∨ ¬ v 156 ∨ v 194 ∨ v 116 ∨ v 2 ∨ ¬ v 57 ∨ ¬ v 35 ∨ v 3 ∨ v 38 ∨ v 12 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b84 : ¬ v 84 := u5x4 h.g15.c1862 b34 b69 b38 b71
  have b40 : v 40 := u5x4 h.g15.c1863 b34 b69 b38 b71
  have b133 : ¬ v 133 := u2x0 h.g24.c3325 b82
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b135 : ¬ v 135 := u2x0 h.g24.c3341 b84
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b11 : v 11 := u4x3 (d7864 v h) b71 b2 b15
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d11217 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 4 ∨ v 2 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b57 : v 57 := u8x0 (d11215 v h) (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b194 : ¬ v 194 := u5x2 (d11181 v h) b4 (neg2 b72) b3 b12
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b34 : v 34 := u12x0 (d11216 v h) b71 (neg2 b156) b194 b116 b2 (neg2 b57) (neg2 b35) b3 b38 b12 (neg2 b33)
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b46 : v 46 := u5x2 h.g42.c5576 b12 b38 b194 b230
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b18 : v 18 := u8x0 (d10651 v h) b59 (neg2 b57) b155 b73 b43 (neg2 b41) b2
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  have b113 : ¬ v 113 := u8x0 (d11206 v h) b157 b155 b110 b26 b43 (neg2 b158) (neg2 b33)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b75 : v 75 := u5x3 h.g21.c2917 b59 b73 b62 b76
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  exact u3x3 h.g23.c3212 (neg2 b115) (neg2 b75) b17

theorem d11218 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 72 ∨ v 4 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : v 57 := u8x0 (d11215 v h) (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b71 : v 71 := u7x0 (d11198 v h) b72 (neg2 b41) b69 b38 (neg2 b25) (neg2 b33)
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b46 : v 46 := u5x2 h.g42.c5576 b12 b38 b194 b230
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  exact u4x4 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57) (neg2 b63)

theorem d11219 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 58 ∨ v 26 ∨ v 72 ∨ ¬ v 57 ∨ v 69 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b62 : v 62 := u5x2 h.g20.c2836 b58 b69 b71 b72
  exact u4x4 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57) (neg2 b62)

theorem d11220 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 41 ∨ v 4 ∨ v 122 ∨ v 3 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  exact u5x5 h.g33.c4140 b3 b122 b41 b194 b230

theorem d11221 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 2 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b57 : v 57 := u8x0 (d11215 v h) (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u10x0 (d11217 v h) b4 b2 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b41 : ¬ v 41 := u10x0 (d11218 v h) b72 b4 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b71 : ¬ v 71 := u6x0 (d11220 v h) b41 b4 b122 b3 b12
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  exact u7x7 (d11219 v h) b71 b58 b26 b72 (neg2 b57) b69 (neg2 b25)

theorem d11222 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 72 ∨ ¬ v 57 ∨ v 69 ∨ v 38 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : v 34 := u5x0 h.g15.c1861 b69 b38 b71 b72
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  exact u7x7 (d11219 v h) b71 b58 b26 b72 (neg2 b57) b69 (neg2 b25)

theorem d11223 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 59 ∨ ¬ v 57 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  exact u4x4 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57) (neg2 b62)

theorem d11224 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 35 ∨ v 69 ∨ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b39 : ¬ v 39 := u7x0 (d11223 v h) b59 (neg2 b57) b76 b73 (neg2 b25) (neg2 b33)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b71 : v 71 := u7x0 (d11222 v h) b72 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b34 : v 34 := u5x0 h.g15.c1867 b69 b38 b39 b72
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  exact u4x4 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34) (neg2 b35)

theorem d11225 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 79 ∨ ¬ v 75 ∨ v 71 ∨ ¬ v 34 ∨ v 116 ∨ v 59 ∨ ¬ v 57 ∨ v 3 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b80 : ¬ v 80 := u5x4 h.g14.c1618 b26 b69 b30 b71
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b74 : v 74 := u5x2 h.g21.c2905 b59 b73 b63 b76
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b113 : ¬ v 113 := u4x0 (d11107 v h) (neg2 b109) (neg2 b7) (neg2 b33)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  exact u3x3 h.g23.c3212 (neg2 b115) (neg2 b75) b17

theorem d11226 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 4 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b57 : v 57 := u8x0 (d11215 v h) (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b72 : v 72 := u10x0 (d11224 v h) (neg2 b4) (neg2 b57) (neg2 b35) b69 b38 b76 b73 (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b6 : ¬ v 6 := u4x1 h.g3.c260 (neg2 b4) (neg2 b34) (neg2 b35)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b71 : ¬ v 71 := u5x3 h.g10.c1132 b6 b73 b12 b76
  have b75 : v 75 := u5x3 h.g10.c1129 b6 b73 b12 b76
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b30 : v 30 := u13x0 (d11225 v h) b79 (neg2 b75) b71 (neg2 b34) b116 b59 (neg2 b57) b3 b76 b73 (neg2 b25) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b96 : ¬ v 96 := u5x4 h.g20.c2837 b58 b69 b62 b71
  have b31 : ¬ v 31 := u4x1 h.g7.c594 (neg2 b25) (neg2 b57) (neg2 b63)
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b195 : ¬ v 195 := u3x0 h.g28.c3730 (neg2 b93) b59
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b34) (neg2 b35)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d11227 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 14 ∨ v 71 ∨ v 64 ∨ ¬ v 4 ∨ v 59 ∨ v 69 ∨ v 76 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b58 : v 58 := u5x0 h.g20.c2838 b69 b62 b71 b64
  exact u4x4 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b58) (neg2 b63)

theorem d11228 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 71 ∨ v 32 ∨ v 64 ∨ ¬ v 4 ∨ v 59 ∨ ¬ v 57 ∨ v 69 ∨ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b62 : v 62 := u9x0 (d11227 v h) (neg2 b14) b71 b64 (neg2 b4) b59 b69 b76 b73
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b26 : v 26 := u5x0 h.g14.c1619 b69 b30 b71 b32
  exact u4x4 h.g2.c236 (neg2 b4) (neg2 b14) (neg2 b26) (neg2 b31)

theorem d11229 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 13 ∨ v 71 ∨ v 32 ∨ v 116 ∨ v 59 ∨ ¬ v 57 ∨ v 3 ∨ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b26 : v 26 := u5x0 h.g14.c1619 b69 b30 b71 b32
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b1 : ¬ v 1 := u4x0 h.g0.c62 (neg2 b13) (neg2 b25) (neg2 b31)
  have b74 : v 74 := u5x2 h.g21.c2905 b59 b73 b63 b76
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  exact u3x3 h.g23.c3212 (neg2 b115) (neg2 b75) b17

theorem d11230 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 32 ∨ v 64 ∨ ¬ v 72 ∨ ¬ v 4 ∨ v 59 ∨ ¬ v 57 ∨ v 3 ∨ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b14 : ¬ v 14 := u12x0 (d11228 v h) b71 b32 b64 (neg2 b4) b59 (neg2 b57) b69 b27 b76 b73 (neg2 b25)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b30 : v 30 := u12x0 (d11229 v h) (neg2 b13) b71 b32 b116 b59 (neg2 b57) b3 b27 b76 b73 (neg2 b25)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b75 : v 75 := u5x3 h.g21.c2917 b59 b73 b62 b76
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b58 : v 58 := u5x0 h.g20.c2838 b69 b62 b71 b64
  have b31 : ¬ v 31 := u4x1 h.g7.c594 (neg2 b25) (neg2 b57) (neg2 b63)
  have b1 : ¬ v 1 := u4x0 h.g2.c174 (neg2 b13) (neg2 b57) (neg2 b63)
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  exact u3x3 h.g23.c3212 (neg2 b115) (neg2 b75) b17

theorem d11231 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : v 57 := u8x0 (d11215 v h) (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b39 : ¬ v 39 := u7x0 (d11223 v h) b59 (neg2 b57) b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b72 : v 72 := u10x0 (d11224 v h) (neg2 b4) (neg2 b57) (neg2 b35) b69 b38 b76 b73 (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b34 : ¬ v 34 := u9x0 (d11226 v h) (neg2 b4) (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b40 : v 40 := u5x4 h.g15.c1869 b34 b69 b38 b39
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b71 : v 71 := u12x0 (d11230 v h) b32 b64 (neg2 b72) (neg2 b4) b59 (neg2 b57) b3 b27 b76 b73 (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b209 : ¬ v 209 := u3x0 h.g29.c3819 (neg2 b81) b38
  have b245 : ¬ v 245 := u3x0 h.g32.c4051 (neg2 b81) b38
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d11232 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u8x0 (d11231 v h) (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b2 : v 2 := u9x1 (d11221 v h) b4 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  exact u10x10 (d11218 v h) (neg2 b41) b72 b4 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)

theorem d11233 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 41 ∨ v 59 ∨ ¬ v 57 ∨ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  exact u4x4 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57) (neg2 b63)

theorem d11234 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 194 ∨ ¬ v 57 ∨ ¬ v 35 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b46 : ¬ v 46 := u8x0 (d11233 v h) (neg2 b41) b59 (neg2 b57) b27 b76 b73 (neg2 b25)
  have b62 : v 62 := u5x4 h.g42.c5578 b12 b38 b46 b194
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  exact u5x5 h.g15.c1704 b27 b73 b30 b31 b76

theorem d11235 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b57 : v 57 := u8x0 (d11215 v h) (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b4 : ¬ v 4 := u8x0 (d11231 v h) (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b2 : v 2 := u9x1 (d11221 v h) b4 (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b71 : ¬ v 71 := u8x0 (d11232 v h) (neg2 b35) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b72 : v 72 := u7x1 (d11222 v h) b71 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b194 : ¬ v 194 := u5x2 (d11181 v h) b4 (neg2 b72) b3 b12
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b41 : ¬ v 41 := u9x0 (d11234 v h) b194 (neg2 b57) (neg2 b35) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11236 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 59 ∨ v 225 ∨ ¬ v 57 ∨ v 35 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  exact u5x5 h.g36.c4667 b5 b35 b153 (neg2 b199) b225

theorem d11237 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 41 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b35 : ¬ v 35 := u7x0 (d11235 v h) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b225 : ¬ v 225 := u4x0 (d7985 v h) b3 b194 b41
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b59 : v 59 := u7x1 (d11223 v h) (neg2 b39) (neg2 b57) b76 b73 (neg2 b25) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b1 : ¬ v 1 := u6x0 (d11236 v h) (neg2 b59) b225 (neg2 b57) b35 b153
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b71 : v 71 := u7x0 (d11222 v h) b72 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b4 : v 4 := u5x1 (d11202 v h) (neg2 b230) (neg2 b71) b3 b12
  exact u4x4 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58) (neg2 b59)

theorem d11238 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 57 ∨ ¬ v 194 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b35 : ¬ v 35 := u7x0 (d11235 v h) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b59 : v 59 := u7x1 (d11223 v h) (neg2 b39) (neg2 b57) b76 b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b71 : v 71 := u7x0 (d11222 v h) b72 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b4 : v 4 := u5x0 (d11199 v h) (neg2 b71) (neg2 b194) b3 b12
  exact u4x4 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58) (neg2 b59)

theorem d11239 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 194 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b35 : ¬ v 35 := u7x0 (d11235 v h) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b59 : v 59 := u7x1 (d11223 v h) (neg2 b39) (neg2 b57) b76 b73 (neg2 b25) (neg2 b33)
  have b72 : v 72 := u9x0 (d11238 v h) (neg2 b57) (neg2 b194) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  exact u5x5 h.g9.c891 b5 b73 b11 b13 b76

theorem d11240 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 51 ∨ v 55 ∨ v 54 ∨ ¬ v 58 ∨ v 189 ∨ ¬ v 49 ∨ v 115 ∨ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b50 : ¬ v 50 := u4x0 h.g9.c764 (neg2 b51) (neg2 b58) (neg2 b59)
  have b72 : v 72 := u5x4 h.g19.c2517 b50 b69 b54 b55
  have b56 : v 56 := u5x4 h.g19.c2519 b50 b69 b54 b55
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b40 : ¬ v 40 := u4x1 h.g7.c651 (neg2 b33) (neg2 b49) (neg2 b56)
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b15 : v 15 := u5x0 h.g44.c6129 b40 b153 b189 b64
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  exact u4x4 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49) (neg2 b56)

theorem d11241 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b35 : ¬ v 35 := u7x0 (d11235 v h) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b194 : v 194 := u8x0 (d11237 v h) b41 b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u8x0 (d11239 v h) (neg2 b194) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b189 : ¬ v 189 := u4x3 (d7989 v h) b3 b57 b41
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  have b51 : v 51 := u5x0 h.g19.c2598 b73 b54 b55 b76
  have b59 : ¬ v 59 := u10x0 (d11240 v h) (neg2 b51) b55 b54 (neg2 b58) b189 (neg2 b49) b115 b3 (neg2 b33)
  have b5 : v 5 := u5x0 h.g36.c4666 b35 b153 b189 b59
  have b1 : ¬ v 1 := u4x0 h.g1.c142 (neg2 b5) (neg2 b49) (neg2 b51)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b50 : v 50 := u5x0 h.g19.c2517 b69 b54 b55 b72
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b26 : ¬ v 26 := u4x1 h.g6.c561 (neg2 b25) (neg2 b49) (neg2 b50)
  have b2 : ¬ v 2 := u4x0 h.g1.c148 (neg2 b5) (neg2 b50) (neg2 b51)
  have b225 : v 225 := u5x4 h.g34.c4423 b2 b34 b153 (neg2 b194)
  exact u10x10 (d11040 v h) (neg2 b116) b26 b57 (neg2 b225) b3 b35 b76 b73 (neg2 b25) (neg2 b33)

theorem d11242 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 194 ∨ v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b35 : ¬ v 35 := u7x0 (d11235 v h) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b41 : v 41 := u7x0 (d11241 v h) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b43 : v 43 := u7x1 (d11200 v h) (neg2 b39) (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b71 : v 71 := u7x0 (d11198 v h) b72 (neg2 b41) b69 b38 (neg2 b25) (neg2 b33)
  have b42 : v 42 := u5x0 h.g17.c2192 b69 b46 b47 b72
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b4 : v 4 := u5x0 (d11199 v h) (neg2 b71) (neg2 b194) b3 b12
  exact u4x4 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42) (neg2 b43)

theorem d11243 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 41 ∨ ¬ v 39 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : v 43 := u7x1 (d11200 v h) (neg2 b39) (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b5 : ¬ v 5 := u4x1 h.g1.c114 (neg2 b1) (neg2 b41) (neg2 b43)
  exact u5x5 h.g9.c891 b5 b73 b11 b13 b76

theorem d11244 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b35 : ¬ v 35 := u7x0 (d11235 v h) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b41 : v 41 := u7x0 (d11241 v h) b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b43 : v 43 := u7x1 (d11200 v h) (neg2 b39) (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b1 : ¬ v 1 := u7x0 (d11243 v h) (neg2 b41) (neg2 b39) b76 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b71 : v 71 := u7x0 (d11198 v h) b72 (neg2 b41) b69 b38 (neg2 b25) (neg2 b33)
  have b42 : v 42 := u5x0 h.g17.c2192 b69 b46 b47 b72
  have b194 : ¬ v 194 := u8x1 (d11242 v h) b72 b3 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b230 : v 230 := u5x4 h.g42.c5576 b12 b38 b46 b194
  have b4 : ¬ v 4 := u4x0 h.g3.c288 (neg2 b6) (neg2 b42) (neg2 b43)
  exact u5x5 (d11202 v h) (neg2 b230) b4 (neg2 b71) b3 b12

theorem d11245 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 41 ∨ ¬ v 3 ∨ v 38 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : ¬ v 35 := u4x1 h.g7.c618 (neg2 b33) (neg2 b41) (neg2 b43)
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  exact u4x4 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d11246 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u6x0 (d11244 v h) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b43 : ¬ v 43 := u8x0 (d11245 v h) (neg2 b41) (neg2 b3) b38 b12 b76 b73 (neg2 b33)
  have b39 : ¬ v 39 := u7x0 (d11200 v h) b43 (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d11247 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 72 ∨ v 113 ∨ v 86 ∨ ¬ v 74 ∨ ¬ v 75 ∨ v 71 ∨ v 6 ∨ v 39 ∨ v 43 ∨ v 41 ∨ v 38 ∨ v 105 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b18 : v 18 := u5x0 h.g12.c1364 b69 (neg2 b74) b71 b72
  have b70 : v 70 := u4x1 h.g10.c1029 b69 b71 b72
  have b34 : v 34 := u5x0 h.g15.c1867 b69 b38 b39 b72
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  exact u3x3 h.g23.c3222 (neg2 b116) (neg2 b88) b41

theorem d11248 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ ¬ v 102 ∨ ¬ v 74 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b17 : v 17 := u3x2 h.g23.c3204 (neg2 b114) (neg2 b74)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d11250 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 69 ∨ v 86 ∨ v 47 ∨ ¬ v 74 ∨ ¬ v 75 ∨ ¬ v 14 ∨ ¬ v 35 ∨ v 39 ∨ v 43 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  exact u5x5 h.g43.c5982 b23 b39 b47 b199 b235

theorem d11251 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 196 ∨ v 233 ∨ v 197 ∨ v 232 ∨ v 23 ∨ v 231 ∨ v 195 ∨ v 47 ∨ v 39 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  exact u5x5 h.g43.c5982 b23 b39 b47 b199 b235

theorem d11256 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 231 ∨ v 195 ∨ v 233 ∨ v 197 ∨ v 17 ∨ v 162 ∨ v 198 ∨ v 234 ∨ v 160 ∨ ¬ v 74 ∨ ¬ v 75 ∨ v 159 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u4x4 (d7993 v h) b235 b163 b199 b17

theorem d11259 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 14 ∨ ¬ v 35 ∨ ¬ v 3 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  exact u5x5 h.g19.c2598 b51 b73 b54 b55 b76

theorem d11260 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 174 ∨ v 210 ∨ v 196 ∨ v 161 ∨ v 197 ∨ v 22 ∨ v 160 ∨ v 209 ∨ v 195 ∨ v 6 ∨ v 173 ∨ v 159 ∨ v 38 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inl z))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b248 : ¬ v 248 := u5x4 h.g42.c5640 b22 b38 b163 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b140 : v 140 := u4x0 h.g41.c5422 b176 b212 b248
  exact u3x3 h.g45.c6468 (neg2 b265) (neg2 b140) b22

theorem d11261 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 310 ∨ v 266 ∨ v 180 ∨ v 23 ∨ v 19 ∨ v 47 ∨ ¬ v 74 ∨ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : v 235 := u5x4 h.g43.c5982 b23 b39 b47 b199
  have b252 : ¬ v 252 := u5x4 h.g43.c5983 b23 b39 b47 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b144 : ¬ v 144 := u3x1 h.g45.c6469 (neg2 b265) b23
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  exact u3x3 h.g49.c6849 (neg2 b311) (neg2 b216) b23

theorem d11262 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 113 ∨ v 86 ∨ v 47 ∨ v 49 ∨ ¬ v 74 ∨ ¬ v 30 ∨ ¬ v 75 ∨ ¬ v 14 ∨ v 71 ∨ ¬ v 35 ∨ v 39 ∨ v 43 ∨ v 41 ∨ ¬ v 3 ∨ v 38 ∨ v 12 ∨ v 105 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b72 : ¬ v 72 := u15x0 (d11260 v h) b174 b210 b196 b161 b197 b22 b160 b209 b195 b6 b173 b159 b38 b12
  have b69 : v 69 := u14x0 (d11247 v h) b72 b113 b86 (neg2 b74) (neg2 b75) b71 b6 b39 b43 b41 b38 b105 (neg2 b33)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b115 : ¬ v 115 := u13x0 (d11250 v h) (neg2 b69) b86 b47 (neg2 b74) (neg2 b75) (neg2 b14) (neg2 b35) b39 b43 b41 (neg2 b3) (neg2 b33)
  have b88 : ¬ v 88 := u11x0 (d11251 v h) b196 b233 b197 b232 b23 b231 b195 b47 b39 b43
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b199 : v 199 := u9x0 (d11261 v h) b310 b266 b180 b23 b19 b47 (neg2 b74) b39
  have b235 : ¬ v 235 := u7x6 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199)
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b212 : ¬ v 212 := u5x3 h.g42.c5642 b22 b38 b163 b235
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b252 : v 252 := u2x1 h.g52.c7166 (neg2 b350)
  have b116 : ¬ v 116 := u3x0 h.g23.c3223 (neg2 b92) b49
  have b319 : ¬ v 319 := u3x0 h.g50.c6915 (neg2 b252) b39
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  exact u2x2 h.g23.c3201 (neg2 b114) b82

theorem d11263 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 14 ∨ ¬ v 35 ∨ ¬ v 3 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  exact u5x5 h.g21.c2923 b59 b73 b62 b63 b76

theorem d11264 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 39 ∨ v 43 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u6x0 (d11244 v h) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b75 : v 75 := u5x3 h.g10.c1129 b6 b73 b12 b76
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b49 : ¬ v 49 := u8x0 (d11259 v h) (neg2 b14) (neg2 b35) (neg2 b3) b76 b73 (neg2 b25) (neg2 b33)
  have b41 : ¬ v 41 := u6x0 (d11246 v h) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u8x0 (d11263 v h) (neg2 b14) (neg2 b35) (neg2 b3) b76 b73 (neg2 b25) (neg2 b33)
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b71 : ¬ v 71 := u5x3 h.g10.c1132 b6 b73 b12 b76
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b86 : ¬ v 86 := u5x2 h.g18.c2264 b43 b73 b47 b76
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b113 : v 113 := u20x1 (d11262 v h) (neg2 b17) b86 b47 b49 (neg2 b74) (neg2 b30) (neg2 b75) (neg2 b14) b71 (neg2 b35) b39 b43 b41 (neg2 b3) b38 b12 b105 (neg2 b25) (neg2 b33)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b72 : ¬ v 72 := u15x0 (d11260 v h) b174 b210 b196 b161 b197 b22 b160 b209 b195 b6 b173 b159 b38 b12
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d11265 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 72 ∨ ¬ v 30 ∨ v 71 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d11270 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 46 ∨ v 160 ∨ ¬ v 47 ∨ v 196 ∨ v 161 ∨ v 197 ∨ v 22 ∨ v 23 ∨ v 195 ∨ v 39 ∨ v 43 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b235 : ¬ v 235 := u7x6 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b88 : ¬ v 88 := u3x1 h.g29.c3753 (neg2 b198) b43
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b55 : v 55 := u5x3 h.g43.c5970 b23 b39 b163 b235
  have b54 : v 54 := u5x3 h.g42.c5645 b22 b38 b163 b235
  exact u4x4 h.g8.c726 (neg2 b46) (neg2 b47) (neg2 b54) (neg2 b55)

theorem d11271 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 199 ∨ ¬ v 46 ∨ ¬ v 47 ∨ v 22 ∨ v 23 ∨ v 39 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u5x4 h.g42.c5641 b22 b38 b163 b199
  have b63 : v 63 := u5x4 h.g43.c5966 b23 b39 b163 b199
  exact u4x4 h.g8.c754 (neg2 b46) (neg2 b47) (neg2 b62) (neg2 b63)

theorem d11275 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 235 ∨ v 127 ∨ ¬ v 122 ∨ v 80 ∨ v 199 ∨ v 72 ∨ ¬ v 17 ∨ v 39 ∨ v 38 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b34 : v 34 := u5x0 h.g16.c1921 b37 b38 b39 b72
  have b36 : v 36 := u5x0 h.g17.c2083 b37 b38 b39 b80
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b33) (neg2 b36)
  have b42 : v 42 := u5x2 h.g35.c4492 b18 (neg2 b122) b199 b235
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  exact u4x4 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b42) (neg2 b44)

theorem d11276 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 72 ∨ v 160 ∨ ¬ v 47 ∨ v 196 ∨ v 161 ∨ v 233 ∨ v 197 ∨ v 232 ∨ v 22 ∨ v 23 ∨ v 231 ∨ ¬ v 17 ∨ v 195 ∨ v 78 ∨ ¬ v 75 ∨ v 71 ∨ v 6 ∨ v 39 ∨ v 43 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 3 ∨ v 38 ∨ v 12 ∨ v 27 ∨ v 105 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b199 : ¬ v 199 := u17x0 (d11270 v h) (neg2 b46) b160 (neg2 b47) b196 b161 b197 b22 b23 b195 b39 b43 b376 b348 b320 b85 b38
  have b163 : v 163 := u8x0 (d11271 v h) b199 (neg2 b46) (neg2 b47) b22 b23 b39 b38
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b37 : v 37 := u11x0 (d11275 v h) b235 b127 (neg2 b122) b80 b199 b72 (neg2 b17) b39 b38 (neg2 b33)
  have b29 : ¬ v 29 := u4x1 h.g6.c508 (neg2 b25) (neg2 b33) (neg2 b37)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b18 : v 18 := u5x0 h.g12.c1427 b21 b22 b71 b72
  have b20 : v 20 := u5x0 h.g13.c1493 b21 b78 (neg2 b75) b80
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b70 : v 70 := u5x2 h.g14.c1653 b26 b29 b71 b72
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b69 : v 69 := u5x1 h.g15.c1867 b34 b38 b39 b72
  have b79 : v 79 := u5x3 h.g11.c1237 b8 (neg2 b69) b12 b80
  exact u3x3 h.g22.c3146 (neg2 b107) (neg2 b79) b27

theorem d11277 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 46 ∨ v 196 ∨ v 233 ∨ v 197 ∨ v 232 ∨ v 22 ∨ v 231 ∨ v 195 ∨ v 43 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  exact u5x5 h.g42.c5657 b22 b38 b46 b199 b235

theorem d11278 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 43 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u6x0 (d11246 v h) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b3 : v 3 := u6x0 (d11244 v h) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b71 : ¬ v 71 := u5x3 h.g10.c1132 b6 b73 b12 b76
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b75 : v 75 := u5x3 h.g10.c1129 b6 b73 b12 b76
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b78 : ¬ v 78 := u5x2 h.g14.c1695 b27 b73 b31 b76
  have b49 : ¬ v 49 := u8x0 (d11259 v h) (neg2 b14) (neg2 b35) (neg2 b3) b76 b73 (neg2 b25) (neg2 b33)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b57 : ¬ v 57 := u8x0 (d11263 v h) (neg2 b14) (neg2 b35) (neg2 b3) b76 b73 (neg2 b25) (neg2 b33)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b47 : v 47 := u8x0 (d11264 v h) b39 b43 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b72 : ¬ v 72 := u15x0 (d11260 v h) b174 b210 b196 b161 b197 b22 b160 b209 b195 b6 b173 b159 b38 b12
  have b46 : ¬ v 46 := u31x0 (d11276 v h) b72 b160 (neg2 b47) b196 b161 b233 b197 b232 b22 b23 b231 (neg2 b17) b195 b78 (neg2 b75) b71 b6 b39 b43 b376 b348 b320 b85 (neg2 b3) b38 b12 b27 b105 (neg2 b25) (neg2 b33)
  have b87 : ¬ v 87 := u5x3 h.g18.c2270 b43 b73 b46 b76
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b88 : ¬ v 88 := u11x0 (d11277 v h) b46 b196 b233 b197 b232 b22 b231 b195 b43 b38
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b106 : ¬ v 106 := u3x0 h.g22.c3140 (neg2 b86) b43
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b265 : v 265 := u8x2 (d11105 v h) b88 b155 b156 b161 b160 b159 b154
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  exact u2x2 (d8055 v h) b261 b262

theorem d11280 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 6 ∨ ¬ v 39 ∨ ¬ v 3 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  exact u7x7 (d11223 v h) (neg2 b39) b59 (neg2 b57) b76 b73 (neg2 b25) (neg2 b33)

theorem d11283 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ v 35 ∨ ¬ v 74 ∨ v 105 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b102 : ¬ v 102 := u4x1 (d11248 v h) (neg2 b114) (neg2 b74) (neg2 b33)
  have b106 : ¬ v 106 := u3x0 h.g22.c3139 (neg2 b82) b35
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d11284 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 22 ∨ v 163 ∨ v 198 ∨ v 234 ∨ v 231 ∨ ¬ v 75 ∨ ¬ v 74 ∨ ¬ v 30 ∨ v 38 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b199 : v 199 := u5x3 h.g42.c5639 b22 b38 b163 b235
  have b54 : v 54 := u5x3 h.g42.c5645 b22 b38 b163 b235
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b49 : ¬ v 49 := u4x2 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b54)
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d11286 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 6 ∨ ¬ v 39 ∨ ¬ v 3 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  exact u5x5 h.g19.c2598 b51 b73 b54 b55 b76

theorem d11287 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : ¬ v 41 := u6x0 (d11246 v h) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b3 : v 3 := u6x0 (d11244 v h) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b39 : v 39 := u7x0 (d11278 v h) b43 b12 b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b6 : v 6 := u5x0 h.g10.c1135 b73 b12 b14 b76
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b75 : v 75 := u5x3 h.g16.c1942 b35 b73 b38 b76
  have b1 : ¬ v 1 := u6x0 (d11087 v h) b43 b41 b35 (neg2 b6) (neg2 b3)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u8x0 (d11280 v h) (neg2 b6) (neg2 b39) (neg2 b3) b76 b73 (neg2 b25) (neg2 b33)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b49 : ¬ v 49 := u8x0 (d11286 v h) (neg2 b6) (neg2 b39) (neg2 b3) b76 b73 (neg2 b25) (neg2 b33)
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b163 : v 163 := u11x2 (d11284 v h) b19 b22 b198 b234 b231 (neg2 b75) (neg2 b74) (neg2 b30) b38 (neg2 b25)
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  exact u3x3 h.g26.c3502 (neg2 b160) (neg2 b74) b19

theorem d11288 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 30 ∨ ¬ v 39 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  exact u4x4 (d7895 v h) b76 b11 b5 b13

theorem d11289 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : ¬ v 41 := u6x0 (d11246 v h) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b3 : v 3 := u6x0 (d11244 v h) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b75 : v 75 := u5x3 h.g16.c1942 b35 b73 b38 b76
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b57 : ¬ v 57 := u8x0 (d11280 v h) (neg2 b6) (neg2 b39) (neg2 b3) b76 b73 (neg2 b25) (neg2 b33)
  have b49 : ¬ v 49 := u8x0 (d11286 v h) (neg2 b6) (neg2 b39) (neg2 b3) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b1 : ¬ v 1 := u8x0 (d11288 v h) (neg2 b30) (neg2 b39) (neg2 b6) (neg2 b3) b76 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b234 : v 234 := u11x4 (d11284 v h) b19 b22 b163 b198 b231 (neg2 b75) (neg2 b74) (neg2 b30) b38 (neg2 b25)
  exact u3x3 h.g31.c3984 (neg2 b234) (neg2 b84) b35

theorem d11290 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 163 ∨ v 72 ∨ v 124 ∨ v 22 ∨ v 23 ∨ v 19 ∨ v 209 ∨ ¬ v 17 ∨ v 39 ∨ ¬ v 75 ∨ v 6 ∨ v 38 ∨ v 12 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : v 235 := u5x4 h.g43.c5964 b23 b39 b163 b199
  have b248 : ¬ v 248 := u5x4 h.g42.c5640 b22 b38 b163 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b140 : ¬ v 140 := u3x1 h.g45.c6468 (neg2 b265) b22
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b84 : ¬ v 84 := u3x1 h.g30.c3835 (neg2 b211) b38
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b18 : v 18 := u3x2 h.g51.c7069 (neg2 b338) (neg2 b158)
  have b123 : v 123 := u5x1 h.g24.c3291 (neg2 b127) b124 b125 b126
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b69 : ¬ v 69 := u3x1 h.g23.c3261 (neg2 b123) b6
  exact u5x5 h.g15.c1867 b34 b69 b38 b39 b72

theorem d11292 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ v 72 ∨ ¬ v 17 ∨ ¬ v 74 ∨ v 39 ∨ v 71 ∨ v 6 ∨ v 38 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b123 : v 123 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : v 81 := u2x1 h.g23.c3259 (neg2 b123)
  have b69 : ¬ v 69 := u3x1 h.g23.c3261 (neg2 b123) b6
  have b34 : v 34 := u5x0 h.g16.c1894 (neg2 b81) b38 b39 b72
  have b18 : v 18 := u5x0 h.g12.c1364 b69 (neg2 b74) b71 b72
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d11293 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 127 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 163 ∨ ¬ v 17 ∨ ¬ v 35 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b58 : ¬ v 58 := u4x2 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b59)
  have b50 : ¬ v 50 := u4x2 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b51)
  exact u5x5 h.g35.c4455 b18 b127 b163 b50 b58

theorem d11294 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 163 ∨ v 72 ∨ ¬ v 17 ∨ ¬ v 35 ∨ v 39 ∨ ¬ v 43 ∨ v 38 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b34 : ¬ v 34 := u8x0 (d11293 v h) b127 (neg2 b51) (neg2 b59) b163 (neg2 b17) (neg2 b35) (neg2 b33)
  have b37 : v 37 := u5x1 h.g16.c1921 b34 b38 b39 b72
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b53 : ¬ v 53 := u4x3 h.g7.c659 (neg2 b35) (neg2 b37) (neg2 b51)
  have b61 : ¬ v 61 := u4x3 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59)
  exact u5x5 h.g40.c5286 b21 b127 b45 b53 b61

theorem d11295 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 234 ∨ v 123 ∨ v 72 ∨ v 245 ∨ v 22 ∨ v 23 ∨ v 209 ∨ v 195 ∨ ¬ v 17 ∨ ¬ v 74 ∨ ¬ v 35 ∨ v 39 ∨ ¬ v 75 ∨ v 6 ∨ ¬ v 43 ∨ v 38 ∨ v 12 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b234 : v 234 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b199 : v 199 := u15x0 (d11290 v h) b163 b72 b124 b22 b23 b19 b209 (neg2 b17) b39 (neg2 b75) b6 b38 b12 (neg2 b33)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b59 : v 59 := u3x2 h.g29.c3754 (neg2 b198) (neg2 b96)
  have b51 : v 51 := u3x2 h.g31.c3986 (neg2 b234) (neg2 b92)
  have b127 : v 127 := u11x0 (d11294 v h) (neg2 b51) (neg2 b59) b163 b72 (neg2 b17) (neg2 b35) b39 (neg2 b43) b38 (neg2 b33)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4067 (neg2 b84) b38
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  exact u2x2 h.g49.c6851 (neg2 b312) b248

theorem d11296 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 176 ∨ v 140 ∨ v 210 ∨ v 246 ∨ v 245 ∨ v 209 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inl z))
  have b140 : ¬ v 140 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b247 : ¬ v 247 := u3x0 h.g32.c4067 (neg2 b84) b38
  have b211 : ¬ v 211 := u3x0 h.g30.c3835 (neg2 b84) b38
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d11297 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 59 ∨ ¬ v 88 ∨ ¬ v 96 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b211 : v 211 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u3x2 h.g30.c3837 (neg2 b211) (neg2 b96)
  have b46 : v 46 := u3x2 h.g30.c3836 (neg2 b211) (neg2 b88)
  exact u4x4 h.g8.c744 (neg2 b43) (neg2 b46) (neg2 b59) (neg2 b62)

theorem d11298 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 247 ∨ ¬ v 162 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b46 : v 46 := u3x2 h.g32.c4068 (neg2 b247) (neg2 b88)
  have b51 : v 51 := u3x2 h.g26.c3521 (neg2 b162) (neg2 b92)
  have b54 : v 54 := u3x2 h.g32.c4069 (neg2 b247) (neg2 b92)
  exact u4x4 h.g8.c716 (neg2 b43) (neg2 b46) (neg2 b51) (neg2 b54)

theorem d11299 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 123 ∨ v 113 ∨ v 72 ∨ v 22 ∨ v 23 ∨ ¬ v 17 ∨ v 57 ∨ v 49 ∨ ¬ v 74 ∨ ¬ v 35 ∨ v 39 ∨ ¬ v 75 ∨ v 6 ∨ ¬ v 43 ∨ v 159 ∨ v 38 ∨ v 12 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b234 : v 234 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b163 : v 163 := u19x0 (d11295 v h) (neg2 b234) b123 b72 b245 b22 b23 b209 b195 (neg2 b17) (neg2 b74) (neg2 b35) b39 (neg2 b75) b6 (neg2 b43) b38 b12 (neg2 b33)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b59 : v 59 := u3x2 h.g26.c3522 (neg2 b162) (neg2 b96)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b211 : ¬ v 211 := u5x0 (d11297 v h) (neg2 b59) (neg2 b88) (neg2 b96) (neg2 b43)
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b347 : ¬ v 347 := u3x0 h.g52.c7147 (neg2 b248) b38
  have b247 : v 247 := u4x3 h.g32.c4070 (neg2 b248) b245 b246
  have b252 : ¬ v 252 := u3x1 h.g49.c6857 (neg2 b312) b23
  have b353 : ¬ v 353 := u2x0 h.g53.c7191 b252
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b92 : ¬ v 92 := u4x0 (d11298 v h) (neg2 b247) (neg2 b162) (neg2 b43)
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b90 : v 90 := u4x1 h.g19.c2411 b89 b91 b92
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b114 : ¬ v 114 := u3x0 h.g23.c3207 (neg2 b90) b49
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d11300 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ v 80 ∨ ¬ v 162 ∨ v 234 ∨ v 123 ∨ v 72 ∨ v 23 ∨ v 195 ∨ ¬ v 17 ∨ v 57 ∨ ¬ v 74 ∨ ¬ v 30 ∨ ¬ v 35 ∨ v 39 ∨ ¬ v 75 ∨ v 6 ∨ ¬ v 43 ∨ v 38 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b247 : v 247 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b96 : v 96 := u2x1 h.g32.c4062 (neg2 b247)
  have b84 : ¬ v 84 := u3x1 h.g32.c4067 (neg2 b247) b38
  have b46 : v 46 := u3x2 h.g32.c4068 (neg2 b247) (neg2 b88)
  have b92 : ¬ v 92 := u4x0 (d11298 v h) (neg2 b247) (neg2 b162) (neg2 b43)
  have b59 : v 59 := u3x2 h.g26.c3522 (neg2 b162) (neg2 b96)
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b62 : ¬ v 62 := u4x3 h.g8.c744 (neg2 b43) (neg2 b46) (neg2 b59)
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b163 : v 163 := u11x2 (d11284 v h) b19 b22 b198 b234 b231 (neg2 b75) (neg2 b74) (neg2 b30) b38 (neg2 b25)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b47 : v 47 := u5x2 h.g43.c5982 b23 b39 b199 b235
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b63 : ¬ v 63 := u4x3 h.g8.c745 (neg2 b43) (neg2 b47) (neg2 b59)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b61 : v 61 := u5x1 h.g20.c2816 b57 b62 b63 (neg2 b96)
  have b37 : v 37 := u11x0 (d11275 v h) b235 b127 (neg2 b122) b80 b199 b72 (neg2 b17) b39 b38 (neg2 b33)
  exact u4x4 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59) (neg2 b61)

theorem d11301 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 312 ∨ v 308 ∨ v 80 ∨ v 235 ∨ v 72 ∨ ¬ v 17 ∨ ¬ v 35 ∨ v 39 ∨ v 6 ∨ ¬ v 43 ∨ v 38 ∨ v 12 ∨ v 105 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inl z))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b199 : ¬ v 199 := u10x0 (d9141 v h) b310 b19 b105 b309 b312 b308 b306 b305 b6
  have b37 : v 37 := u11x0 (d11275 v h) b235 b127 (neg2 b122) b80 b199 b72 (neg2 b17) b39 b38 (neg2 b33)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d11302 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 234 ∨ v 72 ∨ v 23 ∨ v 195 ∨ ¬ v 17 ∨ v 110 ∨ v 57 ∨ ¬ v 74 ∨ ¬ v 30 ∨ ¬ v 35 ∨ v 39 ∨ ¬ v 75 ∨ v 71 ∨ v 6 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 3 ∨ v 38 ∨ v 12 ∨ v 27 ∨ v 105 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b123 : ¬ v 123 := u9x0 (d11292 v h) b72 (neg2 b17) (neg2 b74) b39 b71 b6 b38 (neg2 b33)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b247 : ¬ v 247 := u20x0 (d11300 v h) b80 (neg2 b162) b234 b123 b72 b23 b195 (neg2 b17) b57 (neg2 b74) (neg2 b30) (neg2 b35) b39 (neg2 b75) b6 (neg2 b43) b38 (neg2 b25) (neg2 b33)
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b163 : ¬ v 163 := u15x0 (d11301 v h) b312 b308 b80 b235 b72 (neg2 b17) (neg2 b35) b39 b6 (neg2 b43) b38 b12 b105 (neg2 b33)
  have b198 : v 198 := u11x3 (d11284 v h) b19 b22 b163 b234 b231 (neg2 b75) (neg2 b74) (neg2 b30) b38 (neg2 b25)
  have b55 : v 55 := u5x3 h.g43.c5970 b23 b39 b163 b235
  have b54 : v 54 := u5x3 h.g42.c5645 b22 b38 b163 b235
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b51 : v 51 := u3x2 h.g26.c3521 (neg2 b162) (neg2 b92)
  have b46 : ¬ v 46 := u4x1 h.g8.c716 (neg2 b43) (neg2 b51) (neg2 b54)
  have b47 : ¬ v 47 := u4x1 h.g8.c717 (neg2 b43) (neg2 b51) (neg2 b55)
  have b45 : v 45 := u5x1 h.g17.c2166 b41 b46 b47 (neg2 b88)
  have b37 : ¬ v 37 := u4x1 h.g7.c631 (neg2 b35) (neg2 b43) (neg2 b45)
  have b53 : ¬ v 53 := u4x3 h.g8.c715 (neg2 b43) (neg2 b45) (neg2 b51)
  have b34 : v 34 := u5x0 h.g16.c1921 b37 b38 b39 b72
  have b36 : v 36 := u5x0 h.g17.c2083 b37 b38 b39 b80
  have b21 : v 21 := u5x0 h.g41.c5320 b37 b163 b53 b235
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b33) (neg2 b36)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b70 : v 70 := u5x2 h.g14.c1653 b26 b29 b71 b72
  have b102 : ¬ v 102 := u3x0 h.g22.c3104 (neg2 b74) b18
  have b69 : v 69 := u5x1 h.g12.c1367 b18 (neg2 b74) (neg2 b75) b72
  have b109 : ¬ v 109 := u3x0 h.g22.c3162 (neg2 b69) b8
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  exact u4x4 (d9175 v h) b102 b110 b106 b109

theorem d11303 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 80 ∨ v 72 ∨ ¬ v 17 ∨ v 110 ∨ ¬ v 74 ∨ v 39 ∨ ¬ v 75 ∨ ¬ v 3 ∨ v 38 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b34 : v 34 := u5x0 h.g16.c1921 b37 b38 b39 b72
  have b36 : v 36 := u5x0 h.g17.c2083 b37 b38 b39 b80
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b33) (neg2 b36)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b33) (neg2 b36)
  have b69 : v 69 := u5x1 h.g12.c1367 b18 (neg2 b74) (neg2 b75) b72
  have b109 : ¬ v 109 := u3x0 h.g22.c3162 (neg2 b69) b8
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d11304 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b38 : ¬ v 38 := u6x0 (d11180 v h) b12 (neg2 b33) b76 b73 (neg2 b25)
  have b3 : v 3 := u6x0 (d11244 v h) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b41 : ¬ v 41 := u6x0 (d11246 v h) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b43 : v 43 := u6x0 (d11287 v h) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u6x0 (d11289 v h) b12 b76 b73 (neg2 b25) (neg2 b33)
  have b71 : ¬ v 71 := u5x3 h.g10.c1132 b6 b73 b12 b76
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b75 : v 75 := u5x3 h.g10.c1129 b6 b73 b12 b76
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b78 : ¬ v 78 := u5x2 h.g14.c1695 b27 b73 b31 b76
  have b49 : ¬ v 49 := u8x0 (d11259 v h) (neg2 b14) (neg2 b35) (neg2 b3) b76 b73 (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u8x0 (d11263 v h) (neg2 b14) (neg2 b35) (neg2 b3) b76 b73 (neg2 b25) (neg2 b33)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b72 : ¬ v 72 := u15x0 (d11260 v h) b174 b210 b196 b161 b197 b22 b160 b209 b195 b6 b173 b159 b38 b12
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b123 : ¬ v 123 := u9x0 (d11292 v h) b72 (neg2 b17) (neg2 b74) b39 b71 b6 b38 (neg2 b33)
  have b234 : ¬ v 234 := u19x0 (d11299 v h) b123 b113 b72 b22 b23 (neg2 b17) b57 b49 (neg2 b74) (neg2 b35) b39 (neg2 b75) b6 (neg2 b43) b159 b38 b12 (neg2 b33)
  have b162 : ¬ v 162 := u24x0 (d11302 v h) b234 b72 b23 b195 (neg2 b17) b110 b57 (neg2 b74) (neg2 b30) (neg2 b35) b39 (neg2 b75) b71 b6 (neg2 b43) b41 (neg2 b3) b38 b12 b27 b105 (neg2 b25) (neg2 b33)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b198 : v 198 := u11x3 (d11284 v h) b19 b22 b163 b234 b231 (neg2 b75) (neg2 b74) (neg2 b30) b38 (neg2 b25)
  have b80 : ¬ v 80 := u3x1 h.g29.c3751 (neg2 b198) b27
  have b37 : v 37 := u11x0 (d11303 v h) b80 b72 (neg2 b17) b110 (neg2 b74) b39 (neg2 b75) (neg2 b3) b38 (neg2 b33)
  have b29 : ¬ v 29 := u4x1 h.g6.c508 (neg2 b25) (neg2 b33) (neg2 b37)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b18 : v 18 := u5x0 h.g12.c1427 b21 b22 b71 b72
  have b20 : v 20 := u5x0 h.g13.c1493 b21 b78 (neg2 b75) b80
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b69 : v 69 := u5x1 h.g15.c1867 b34 b38 b39 b72
  have b70 : v 70 := u5x2 h.g14.c1653 b26 b29 b71 b72
  have b79 : v 79 := u5x3 h.g11.c1237 b8 (neg2 b69) b12 b80
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d11305 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 18 ∨ v 34 ∨ ¬ v 74 ∨ ¬ v 75 ∨ ¬ v 17 ∨ v 39 ∨ v 38 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b37 : v 37 := u5x1 h.g16.c1921 b34 b38 b39 b72
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  exact u4x4 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33) (neg2 b37)

theorem d11306 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 17 ∨ v 39 ∨ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b70 : ¬ v 70 := u5x2 h.g10.c1126 b6 b73 b14 b76
  have b74 : v 74 := u5x2 h.g10.c1117 b6 b73 b14 b76
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b72 : v 72 := u9x0 (d11305 v h) b18 b34 (neg2 b74) (neg2 b75) (neg2 b17) b39 b38 (neg2 b33)
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d11307 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 59 ∨ ¬ v 57 ∨ v 195 ∨ ¬ v 262 ∨ v 69 ∨ v 19 ∨ v 22 ∨ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b232 : ¬ v 232 := u3x0 h.g31.c3965 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b71 : ¬ v 71 := u5x3 h.g10.c1123 b6 b73 (neg2 b70) b76
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b72 : v 72 := u7x1 (d11222 v h) b71 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : v 235 := u5x4 h.g42.c5639 b22 b38 b163 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b231 : v 231 := u5x1 h.g31.c3987 (neg2 b235) b232 b233 b234
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b93 : v 93 := u2x1 h.g31.c3955 (neg2 b231)
  have b123 : v 123 := u5x1 h.g24.c3291 (neg2 b127) b124 b125 b126
  exact u3x3 h.g23.c3266 (neg2 b123) (neg2 b93) b59

theorem d11308 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 72 ∨ ¬ v 6 ∨ v 225 ∨ v 49 ∨ v 3 ∨ ¬ v 35 ∨ v 38 ∨ ¬ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b10 : v 10 := u5x1 h.g10.c1094 b3 (neg2 b70) b67 (neg2 b72)
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d11310 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 59 ∨ ¬ v 57 ∨ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  exact u4x4 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57) (neg2 b63)

theorem d11311 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 270 ∨ v 272 ∨ ¬ v 230 ∨ ¬ v 158 ∨ ¬ v 35 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inl z))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b269 : ¬ v 269 := u4x1 (d9776 v h) (neg2 b136) (neg2 b25) (neg2 b1)
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d11312 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 49 ∨ ¬ v 17 ∨ v 39 ∨ v 22 ∨ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b3 : ¬ v 3 := u8x0 (d11306 v h) (neg2 b17) b39 b38 b76 b73 (neg2 b25) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b225 : ¬ v 225 := u4x0 (d7991 v h) b3 b49 b41
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b57 : v 57 := u4x1 (d7992 v h) b3 b41 b49
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b6 : v 6 := u13x0 (d11307 v h) b59 (neg2 b57) b195 (neg2 b262) b69 b19 b22 b38 b76 b73 (neg2 b25) (neg2 b33)
  have b74 : v 74 := u7x0 (d11310 v h) b59 (neg2 b57) b27 b76 b73 (neg2 b25)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b272 : ¬ v 272 := u3x0 h.g46.c6522 (neg2 b230) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b1 : ¬ v 1 := u9x0 (d11311 v h) b270 b272 (neg2 b230) (neg2 b158) (neg2 b35) b27 (neg2 b25) (neg2 b33)
  have b72 : v 72 := u5x4 h.g15.c1867 b34 b69 b38 b39
  exact u9x9 (d11308 v h) b1 (neg2 b72) (neg2 b6) b225 b49 b3 (neg2 b35) b38 (neg2 b12)

theorem d11313 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 6 ∨ v 1 ∨ ¬ v 41 ∨ v 49 ∨ v 3 ∨ ¬ v 35 ∨ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b225 : v 225 := u9x3 (d11308 v h) b1 (neg2 b72) (neg2 b6) b49 b3 (neg2 b35) b38 (neg2 b12)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b46 : ¬ v 46 := u8x0 (d11233 v h) (neg2 b41) b59 (neg2 b57) b27 b76 b73 (neg2 b25)
  have b62 : v 62 := u5x2 h.g21.c2920 b59 b73 (neg2 b95) b76
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  exact u5x5 h.g15.c1704 b27 b73 b30 b31 b76

theorem d11314 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 69 ∨ ¬ v 17 ∨ v 39 ∨ v 22 ∨ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b34 : v 34 := u5x0 h.g15.c1867 b69 b38 b39 b72
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b75 : ¬ v 75 := u5x3 h.g12.c1376 b18 b69 b22 b72
  exact u4x4 h.g12.c1273 b73 b74 b75 b76

theorem d11315 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 195 ∨ ¬ v 72 ∨ ¬ v 70 ∨ ¬ v 262 ∨ v 19 ∨ ¬ v 35 ∨ v 22 ∨ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b232 : ¬ v 232 := u3x0 h.g31.c3965 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : v 235 := u5x4 h.g42.c5639 b22 b38 b163 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b231 : v 231 := u5x1 h.g31.c3987 (neg2 b235) b232 b233 b234
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b93 : v 93 := u2x1 h.g31.c3955 (neg2 b231)
  have b123 : v 123 := u5x1 h.g24.c3291 (neg2 b127) b124 b125 b126
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b59 : v 59 := u3x2 h.g23.c3266 (neg2 b123) (neg2 b93)
  exact u4x4 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57) (neg2 b59)

theorem d11317 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 204 ∨ v 240 ∨ ¬ v 158 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  exact u5x5 h.g36.c4591 b26 b34 (neg2 b158) b204 b240

theorem d11318 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 43 ∨ ¬ v 41 ∨ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  exact u4x4 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41) (neg2 b47)

theorem d11319 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 17 ∨ v 39 ∨ v 22 ∨ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : ¬ v 3 := u8x0 (d11306 v h) (neg2 b17) b39 b38 b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : v 72 := u9x0 (d11314 v h) b69 (neg2 b17) b39 b22 b38 b76 b73 (neg2 b33)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b41 : v 41 := u10x0 (d11312 v h) b49 (neg2 b17) b39 b22 b38 b76 b73 (neg2 b25) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b6 : v 6 := u12x0 (d11315 v h) b195 (neg2 b72) (neg2 b70) (neg2 b262) b19 (neg2 b35) b22 b38 b76 b73 (neg2 b33)
  have b1 : v 1 := u12x2 (d11313 v h) (neg2 b72) (neg2 b6) (neg2 b41) b49 b3 (neg2 b35) b38 b76 b73 (neg2 b25) (neg2 b33)
  have b74 : v 74 := u7x0 (d11318 v h) b43 (neg2 b41) b27 b76 b73 (neg2 b25)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b40 : v 40 := u5x4 h.g15.c1869 b34 b69 b38 b39
  have b48 : ¬ v 48 := u4x3 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41)
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b75 : ¬ v 75 := u4x2 (d10805 v h) b24 (neg2 b74) b15
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b46 : v 46 := u5x2 h.g18.c2269 b43 b73 b75 b48
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d11320 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 221 ∨ v 50 ∨ v 34 ∨ v 224 ∨ v 116 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b2 : v 2 := u5x0 h.g34.c4426 b34 b153 b50 b225
  exact u2x2 (d9839 v h) (neg2 b2) (neg2 b1)

theorem d11321 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 49 ∨ v 224 ∨ v 116 ∨ v 3 ∨ ¬ v 17 ∨ v 39 ∨ v 38 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b40 : v 40 := u5x4 h.g15.c1869 b34 b69 b38 b39
  have b58 : v 58 := u5x4 h.g36.c4599 b26 b34 (neg2 b158) b50
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b56 : ¬ v 56 := u4x3 h.g7.c651 (neg2 b33) (neg2 b40) (neg2 b49)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b71 : ¬ v 71 := u7x0 (d11320 v h) b221 b50 b34 b224 b116 b3
  have b30 : v 30 := u5x2 h.g14.c1619 b26 b69 b71 b32
  have b54 : v 54 := u5x2 h.g19.c2513 b50 b69 b71 b56
  exact u4x4 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49) (neg2 b54)

theorem d11322 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 39 ∨ v 22 ∨ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b3 : ¬ v 3 := u8x0 (d11306 v h) (neg2 b17) b39 b38 b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b72 : v 72 := u9x0 (d11314 v h) b69 (neg2 b17) b39 b22 b38 b76 b73 (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b49 : v 49 := u9x0 (d11319 v h) (neg2 b17) b39 b22 b38 b76 b73 (neg2 b25) (neg2 b33)
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b18 : ¬ v 18 := u10x0 (d11321 v h) (neg2 b49) b224 b116 b3 (neg2 b17) b39 b38 (neg2 b25) (neg2 b33)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  exact u4x4 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49) (neg2 b55)

theorem d11323 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 51 ∨ ¬ v 49 ∨ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  exact u4x4 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49) (neg2 b55)

theorem d11326 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 31 ∨ ¬ v 70 ∨ ¬ v 35 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  exact u5x5 h.g10.c1126 b6 b73 (neg2 b70) b14 b76

theorem d11329 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 74 ∨ ¬ v 35 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  exact u7x7 (d11310 v h) b74 b59 (neg2 b57) b27 b76 b73 (neg2 b25)

theorem d11333 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 140 ∨ v 173 ∨ v 174 ∨ v 246 ∨ v 245 ∨ v 38 ∨ v 210 ∨ v 209 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b140 : ¬ v 140 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b175 : ¬ v 175 := u3x0 h.g27.c3603 (neg2 b84) b38
  have b176 : v 176 := u8x1 (d11296 v h) (neg2 b84) b140 b210 b246 b245 b209 b38
  exact u4x4 h.g27.c3606 (neg2 b176) b173 b174 b175

theorem d11343 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 250 ∨ v 214 ∨ v 178 ∨ v 13 ∨ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b179 : ¬ v 179 := u3x0 h.g27.c3628 (neg2 b84) b39
  have b215 : ¬ v 215 := u3x0 h.g30.c3860 (neg2 b84) b39
  have b251 : ¬ v 251 := u3x0 h.g33.c4092 (neg2 b84) b39
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d11346 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 173 ∨ v 209 ∨ v 210 ∨ v 174 ∨ v 246 ∨ v 305 ∨ v 245 ∨ ¬ v 70 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b247 : ¬ v 247 := u3x0 h.g32.c4067 (neg2 b84) b38
  have b211 : ¬ v 211 := u3x0 h.g30.c3835 (neg2 b84) b38
  have b175 : ¬ v 175 := u3x0 h.g27.c3603 (neg2 b84) b38
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d11348 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 1 ∨ ¬ v 31 ∨ ¬ v 35 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b11 : v 11 := u4x1 (d7895 v h) b76 b5 b13
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d11349 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 3 ∨ ¬ v 31 ∨ v 57 ∨ ¬ v 35 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b11 : v 11 := u4x1 (d7895 v h) b76 b5 b13
  have b41 : ¬ v 41 := u8x0 (d11348 v h) (neg2 b1) (neg2 b31) (neg2 b35) b76 b73 (neg2 b25) (neg2 b33)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  exact u5x5 h.g19.c2598 b51 b73 b54 b55 b76

theorem d11351 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 225 ∨ ¬ v 75 ∨ ¬ v 18 ∨ v 57 ∨ v 221 ∨ v 3 ∨ v 39 ∨ v 38 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b34 : v 34 := u5x0 h.g15.c1868 b69 b38 b39 (neg2 b84)
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  exact u3x3 h.g30.c3908 (neg2 b223) (neg2 b75) b17

theorem d11352 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 54 ∨ ¬ v 49 ∨ v 39 ∨ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b22 : ¬ v 22 := u4x1 h.g5.c453 (neg2 b17) (neg2 b49) (neg2 b54)
  exact u8x8 (d11322 v h) (neg2 b17) b39 b22 b38 b76 b73 (neg2 b25) (neg2 b33)

theorem d11354 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 49 ∨ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b30 : ¬ v 30 := u4x1 h.g6.c565 (neg2 b25) (neg2 b49) (neg2 b54)
  have b46 : ¬ v 46 := u4x1 h.g8.c705 (neg2 b41) (neg2 b49) (neg2 b54)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  exact u4x4 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41) (neg2 b47)

theorem d11355 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 35 ∨ ¬ v 49 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b54 : ¬ v 54 := u8x0 (d11354 v h) b43 (neg2 b41) (neg2 b49) b27 b76 b73 (neg2 b25)
  have b55 : v 55 := u5x3 h.g19.c2598 b51 b73 b54 b76
  have b31 : ¬ v 31 := u4x1 h.g6.c566 (neg2 b25) (neg2 b49) (neg2 b55)
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d11358 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 30 ∨ ¬ v 55 ∨ ¬ v 35 ∨ ¬ v 49 ∨ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  exact u4x4 (d7895 v h) b76 b11 b5 b13

theorem d11359 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 30 ∨ v 39 ∨ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  exact u8x8 (d11322 v h) (neg2 b17) b39 b22 b38 b76 b73 (neg2 b25) (neg2 b33)

theorem d11361 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 54 ∨ v 41 ∨ ¬ v 49 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u7x2 (d11178 v h) (neg2 b49) (neg2 b35) b76 b73 (neg2 b25) (neg2 b33)
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b74 : v 74 := u7x0 (d11323 v h) b51 (neg2 b49) b27 b76 b73 (neg2 b25)
  have b55 : v 55 := u5x3 h.g19.c2598 b51 b73 b54 b76
  have b75 : v 75 := u5x3 h.g19.c2592 b51 b73 b54 b76
  have b31 : ¬ v 31 := u4x1 h.g6.c566 (neg2 b25) (neg2 b49) (neg2 b55)
  have b39 : ¬ v 39 := u4x1 h.g7.c650 (neg2 b33) (neg2 b49) (neg2 b55)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b3 : ¬ v 3 := u4x0 h.g2.c229 (neg2 b12) (neg2 b25) (neg2 b30)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u4x0 (d11248 v h) (neg2 b102) (neg2 b74) (neg2 b33)
  have b1 : ¬ v 1 := u8x0 (d11358 v h) (neg2 b30) (neg2 b55) (neg2 b35) (neg2 b49) b76 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : ¬ v 17 := u8x0 (d11359 v h) (neg2 b30) b39 b38 b76 b73 (neg2 b25) (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b34 : v 34 := u5x0 h.g15.c1868 b69 b38 b39 (neg2 b84)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b71 : v 71 := u5x3 h.g19.c2511 b50 b69 b54 b72
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11362 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 6 ∨ ¬ v 51 ∨ v 55 ∨ v 3 ∨ v 30 ∨ v 54 ∨ v 41 ∨ ¬ v 49 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b50 : v 50 := u5x0 h.g19.c2517 b69 b54 b55 b72
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b26 : ¬ v 26 := u4x1 h.g6.c561 (neg2 b25) (neg2 b49) (neg2 b50)
  have b4 : ¬ v 4 := u4x0 h.g3.c316 (neg2 b6) (neg2 b50) (neg2 b51)
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11363 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 116 ∨ ¬ v 18 ∨ v 69 ∨ ¬ v 75 ∨ ¬ v 31 ∨ v 114 ∨ ¬ v 38 ∨ v 54 ∨ ¬ v 49 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b1 : ¬ v 1 := u7x0 (d11119 v h) b72 b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b50 : v 50 := u5x0 h.g19.c2517 b69 b54 b55 b72
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : ¬ v 17 := u4x0 h.g5.c449 (neg2 b18) (neg2 b49) (neg2 b50)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  exact u3x3 h.g23.c3212 (neg2 b115) (neg2 b75) b17

theorem d11364 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 72 ∨ v 116 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 51 ∨ ¬ v 75 ∨ v 114 ∨ v 3 ∨ v 41 ∨ ¬ v 49 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b26 : ¬ v 26 := u4x1 h.g6.c561 (neg2 b25) (neg2 b49) (neg2 b50)
  have b17 : ¬ v 17 := u4x0 h.g5.c449 (neg2 b18) (neg2 b49) (neg2 b50)
  have b4 : ¬ v 4 := u4x0 h.g3.c316 (neg2 b6) (neg2 b50) (neg2 b51)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b43 : v 43 := u8x5 (d11206 v h) (neg2 b113) b157 b155 b110 b26 (neg2 b158) (neg2 b33)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b42 : ¬ v 42 := u4x0 h.g8.c708 (neg2 b43) (neg2 b50) (neg2 b51)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  exact u5x5 (d10288 v h) b42 b34 b41 b3 b2

theorem d11365 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 51 ∨ ¬ v 38 ∨ ¬ v 49 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b5 : ¬ v 5 := u4x1 h.g1.c142 (neg2 b1) (neg2 b49) (neg2 b51)
  exact u5x5 h.g9.c891 b5 b73 b11 b13 b76

theorem d11366 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 113 ∨ ¬ v 18 ∨ ¬ v 51 ∨ ¬ v 75 ∨ ¬ v 31 ∨ v 114 ∨ v 3 ∨ ¬ v 38 ∨ v 54 ∨ v 41 ∨ ¬ v 49 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b116 : ¬ v 116 := u10x0 (d11362 v h) (neg2 b6) (neg2 b51) b55 b3 b30 b54 b41 (neg2 b49) (neg2 b25)
  have b72 : v 72 := u12x0 (d11363 v h) b116 (neg2 b18) b69 (neg2 b75) (neg2 b31) b114 (neg2 b38) b54 (neg2 b49) (neg2 b25) (neg2 b33)
  have b50 : ¬ v 50 := u13x0 (d11364 v h) (neg2 b72) b116 (neg2 b6) (neg2 b18) (neg2 b51) (neg2 b75) b114 b3 b41 (neg2 b49) (neg2 b25) (neg2 b33)
  have b56 : v 56 := u5x4 h.g19.c2519 b50 b69 b54 b55
  have b32 : ¬ v 32 := u4x1 h.g6.c567 (neg2 b25) (neg2 b49) (neg2 b56)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b26 : v 26 := u5x0 h.g14.c1619 b69 b30 b71 b32
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d11367 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 54 ∨ v 41 ∨ ¬ v 49 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : ¬ v 35 := u8x0 (d11361 v h) b54 b41 (neg2 b49) b76 b73 (neg2 b25) (neg2 b33)
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b38 : v 38 := u5x2 h.g16.c1948 b35 b73 b39 b76
  have b82 : ¬ v 82 := u5x2 h.g16.c1939 b35 b73 b39 b76
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b3 : ¬ v 3 := u4x0 h.g3.c257 (neg2 b12) (neg2 b33) (neg2 b38)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b51 : v 51 := u5x0 h.g19.c2598 b73 b54 b55 b76
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b1 : ¬ v 1 := u8x0 (d11365 v h) (neg2 b51) (neg2 b38) (neg2 b49) b76 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b6 : ¬ v 6 := u14x0 (d11366 v h) b113 (neg2 b18) (neg2 b51) (neg2 b75) (neg2 b31) b114 b3 (neg2 b38) b54 b41 (neg2 b49) (neg2 b25) (neg2 b33)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u5x3 h.g10.c1123 b6 b73 (neg2 b70) b76
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b50 : v 50 := u5x0 h.g19.c2517 b69 b54 b55 b72
  have b26 : v 26 := u5x0 h.g14.c1617 b69 b30 b71 b72
  exact u4x4 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d11368 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 38 ∨ v 3 ∨ v 55 ∨ v 54 ∨ v 41 ∨ ¬ v 49 ∨ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b51 : v 51 := u5x0 h.g19.c2598 b73 b54 b55 b76
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b50 : v 50 := u5x0 h.g19.c2517 b69 b54 b55 b72
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b71 : v 71 := u5x3 h.g15.c1861 b34 b69 b38 b72
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b4 : ¬ v 4 := u4x0 h.g3.c316 (neg2 b6) (neg2 b50) (neg2 b51)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11369 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 41 ∨ ¬ v 49 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b35 : ¬ v 35 := u8x0 (d11361 v h) b54 b41 (neg2 b49) b76 b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u8x0 (d11367 v h) b54 b41 (neg2 b49) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b51 : v 51 := u5x0 h.g19.c2598 b73 b54 b55 b76
  have b3 : ¬ v 3 := u4x0 h.g2.c229 (neg2 b12) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : ¬ v 116 := u10x0 (d11368 v h) b38 b3 b55 b54 b41 (neg2 b49) b76 b73 (neg2 b33)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b5 : ¬ v 5 := u4x1 h.g1.c142 (neg2 b1) (neg2 b49) (neg2 b51)
  exact u5x5 h.g9.c891 b5 b73 b11 b13 b76

theorem d11370 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 35 ∨ ¬ v 31 ∨ ¬ v 54 ∨ ¬ v 49 ∨ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  exact u4x4 (d7895 v h) b76 b11 b5 b13

theorem d11371 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 49 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b54 : v 54 := u7x0 (d11369 v h) b41 (neg2 b49) b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u4x1 h.g7.c649 (neg2 b33) (neg2 b49) (neg2 b54)
  have b3 : ¬ v 3 := u4x0 h.g3.c313 (neg2 b12) (neg2 b49) (neg2 b54)
  have b30 : ¬ v 30 := u4x1 h.g6.c565 (neg2 b25) (neg2 b49) (neg2 b54)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b17 : ¬ v 17 := u9x0 (d11352 v h) (neg2 b54) (neg2 b49) b39 b38 b76 b73 (neg2 b25) (neg2 b33)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b1 : ¬ v 1 := u8x0 (d11370 v h) (neg2 b35) (neg2 b31) (neg2 b54) (neg2 b49) b76 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b34 : v 34 := u5x0 h.g15.c1868 b69 b38 b39 (neg2 b84)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11372 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 49 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u6x0 (d11371 v h) (neg2 b49) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b43 : v 43 := u7x1 (d11200 v h) (neg2 b39) (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b51 : ¬ v 51 := u4x3 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  exact u5x5 h.g19.c2598 b51 b73 b54 b55 b76

theorem d11373 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b41 : v 41 := u6x0 (d11371 v h) (neg2 b49) b76 b73 (neg2 b25) (neg2 b33)
  have b35 : ¬ v 35 := u7x1 (d11355 v h) (neg2 b41) (neg2 b49) b76 b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u6x0 (d11372 v h) (neg2 b49) b76 b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u5x2 h.g16.c1948 b35 b73 b39 b76
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b51 : v 51 := u5x0 h.g19.c2598 b73 b54 b55 b76
  have b43 : v 43 := u5x0 h.g18.c2273 b73 b46 b47 b76
  exact u4x4 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49) (neg2 b51)

theorem d11375 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 18 ∨ v 47 ∨ v 46 ∨ ¬ v 41 ∨ ¬ v 75 ∨ v 3 ∨ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  have b48 : v 48 := u5x4 h.g17.c2194 b42 b69 b46 b47
  exact u4x4 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41) (neg2 b48)

theorem d11376 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 41 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b43 : v 43 := u5x0 h.g18.c2273 b73 b46 b47 b76
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b5 : ¬ v 5 := u4x1 h.g1.c114 (neg2 b1) (neg2 b41) (neg2 b43)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  exact u5x5 h.g9.c891 b5 b73 b11 b13 b76

theorem d11377 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b3 : ¬ v 3 := u4x0 h.g3.c257 (neg2 b12) (neg2 b33) (neg2 b38)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b35 : ¬ v 35 := u7x1 (d11177 v h) (neg2 b41) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b43 : v 43 := u5x0 h.g18.c2273 b73 b46 b47 b76
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b115 : ¬ v 115 := u9x0 (d11375 v h) (neg2 b18) b47 b46 (neg2 b41) (neg2 b75) b3 b30 (neg2 b25)
  have b1 : ¬ v 1 := u7x0 (d11376 v h) (neg2 b41) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b42 : v 42 := u5x0 h.g17.c2192 b69 b46 b47 b72
  have b34 : ¬ v 34 := u4x1 h.g7.c617 (neg2 b33) (neg2 b41) (neg2 b42)
  have b26 : ¬ v 26 := u4x1 h.g6.c533 (neg2 b25) (neg2 b41) (neg2 b42)
  have b17 : ¬ v 17 := u4x0 h.g5.c421 (neg2 b18) (neg2 b41) (neg2 b42)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b37 : ¬ v 37 := u4x2 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b38)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b36 : v 36 := u5x0 h.g17.c2066 b37 b78 b39 (neg2 b84)
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b8 : ¬ v 8 := u4x0 h.g3.c272 (neg2 b12) (neg2 b36) (neg2 b38)
  have b44 : ¬ v 44 := u4x3 h.g7.c619 (neg2 b33) (neg2 b36) (neg2 b41)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b48 : v 48 := u5x4 h.g18.c2377 b44 (neg2 b85) b46 b79
  have b16 : v 16 := u5x4 h.g11.c1197 b8 b77 b78 (neg2 b71)
  exact u4x4 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b43) (neg2 b48)

theorem d11380 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 18 ∨ v 63 ∨ v 62 ∨ ¬ v 57 ∨ ¬ v 75 ∨ v 3 ∨ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  have b64 : v 64 := u5x4 h.g20.c2844 b58 b69 b62 b63
  exact u4x4 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57) (neg2 b64)

theorem d11381 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u5x0 (d11373 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b3 : ¬ v 3 := u4x0 h.g3.c257 (neg2 b12) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b41 : ¬ v 41 := u6x0 (d11377 v h) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b57 : v 57 := u4x1 (d7992 v h) b3 b41 b49
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b225 : ¬ v 225 := u4x0 (d7991 v h) b3 b49 b41
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b35 : ¬ v 35 := u7x1 (d11179 v h) (neg2 b57) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b59 : v 59 := u8x3 (d11047 v h) (neg2 b57) (neg2 b31) (neg2 b38) b76 b73 (neg2 b25) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b1 : ¬ v 1 := u6x0 (d11236 v h) (neg2 b59) b225 (neg2 b57) b35 b153
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b115 : ¬ v 115 := u9x0 (d11380 v h) (neg2 b18) b63 b62 (neg2 b57) (neg2 b75) b3 b30 (neg2 b25)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b17 : ¬ v 17 := u9x2 (d11139 v h) (neg2 b57) b72 (neg2 b18) b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b235 : v 235 := u4x1 (d8017 v h) b17 b41 b49
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b5 : v 5 := u5x0 h.g36.c4665 b35 b153 b189 (neg2 b235)
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  exact u5x5 h.g35.c4430 b2 b34 (neg2 b158) b189 (neg2 b230)

theorem d11382 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 116 ∨ v 3 ∨ ¬ v 31 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : ¬ v 49 := u5x0 (d11373 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b203 : ¬ v 203 := u2x0 h.g29.c3780 b92
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b34 : v 34 := u5x0 h.g15.c1868 b69 b38 b39 (neg2 b84)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b200 : ¬ v 200 := u2x0 h.g29.c3756 b89
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b74 : v 74 := u7x1 (d11329 v h) (neg2 b57) (neg2 b35) b76 b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b71 : v 71 := u7x0 (d11222 v h) b72 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b34) (neg2 b35)
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b13 : v 13 := u5x0 h.g42.c5804 b39 b153 b189 b63
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b1 : ¬ v 1 := u4x0 h.g0.c62 (neg2 b13) (neg2 b25) (neg2 b31)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b36 : v 36 := u10x1 (d11120 v h) (neg2 b34) (neg2 b84) b68 (neg2 b74) (neg2 b102) b39 (neg2 b75) (neg2 b25) (neg2 b33)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b61 : ¬ v 61 := u4x2 h.g4.c359 (neg2 b10) (neg2 b12) (neg2 b62)
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b9 : v 9 := u5x0 h.g39.c5154 b37 b153 b189 b61
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b29 : ¬ v 29 := u4x2 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b31)
  exact u5x5 h.g41.c5397 b29 b37 b168 b204 b61

theorem d11383 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 3 ∨ ¬ v 31 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b49 : ¬ v 49 := u5x0 (d11373 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b57 : ¬ v 57 := u8x0 (d11382 v h) (neg2 b116) b3 (neg2 b31) b76 b73 (neg2 b25) (neg2 b33)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b1 : ¬ v 1 := u9x0 (d11349 v h) b3 (neg2 b31) b57 (neg2 b35) b76 b73 (neg2 b25) (neg2 b33)
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b71 : v 71 := u7x0 (d11198 v h) b72 (neg2 b41) b69 b38 (neg2 b25) (neg2 b33)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d11384 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 3 ∨ ¬ v 31 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b116 : ¬ v 116 := u7x0 (d11383 v h) b3 (neg2 b31) b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b49 : ¬ v 49 := u5x0 (d11373 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u9x0 (d11349 v h) b3 (neg2 b31) b57 (neg2 b35) b76 b73 (neg2 b25) (neg2 b33)
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  exact u8x8 (d11322 v h) (neg2 b17) b39 b22 b38 b76 b73 (neg2 b25) (neg2 b33)

theorem d11385 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 62 ∨ ¬ v 57 ∨ v 39 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b22 : v 22 := u8x2 (d11322 v h) (neg2 b17) b39 b38 b76 b73 (neg2 b25) (neg2 b33)
  exact u4x4 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57) (neg2 b62)

theorem d11386 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 31 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : ¬ v 116 := u7x0 (d11383 v h) b3 (neg2 b31) b76 b73 (neg2 b25) (neg2 b33)
  have b57 : v 57 := u7x0 (d11384 v h) b3 (neg2 b31) b76 b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b17 : ¬ v 17 := u8x0 (d11385 v h) (neg2 b62) (neg2 b57) b39 b76 b73 (neg2 b25) (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  exact u4x4 (d7895 v h) b76 b11 b5 b13

theorem d11387 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b49 : ¬ v 49 := u5x0 (d11373 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b3 : v 3 := u6x0 (d11386 v h) (neg2 b31) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b17 : ¬ v 17 := u8x1 (d11306 v h) (neg2 b3) b39 b38 b76 b73 (neg2 b25) (neg2 b33)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b70 : ¬ v 70 := u8x2 (d11326 v h) (neg2 b3) (neg2 b31) (neg2 b35) b76 b73 (neg2 b25) (neg2 b33)
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b74 : v 74 := u5x2 h.g10.c1117 b6 b73 b14 b76
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b8 : v 8 := u3x2 h.g22.c3162 (neg2 b109) (neg2 b69)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c20 (neg2 b7) (neg2 b8) (neg2 b12)
  have b37 : v 37 := u5x1 h.g17.c2084 b36 b38 b39 (neg2 b84)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b225 : v 225 := u5x4 h.g41.c5477 b11 b38 b153 b189
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b57 : ¬ v 57 := u4x2 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b62)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  exact u3x3 h.g23.c3224 (neg2 b116) (neg2 b96) b57

theorem d11388 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 39 ∨ v 17 ∨ ¬ v 75 ∨ v 57 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u5x0 (d11387 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b3 : ¬ v 3 := u4x0 h.g2.c229 (neg2 b12) (neg2 b25) (neg2 b30)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b49 : ¬ v 49 := u5x0 (d11373 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b114 : ¬ v 114 := u4x0 (d11248 v h) (neg2 b102) (neg2 b74) (neg2 b33)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b199 : ¬ v 199 := u7x1 (d9241 v h) (neg2 b163) b382 b354 b326 b93 b59
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b72 : ¬ v 72 := u12x0 (d11313 v h) (neg2 b6) b1 (neg2 b41) b49 b3 (neg2 b35) b38 b76 b73 (neg2 b25) (neg2 b33)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b34 : v 34 := u5x0 h.g15.c1867 b69 b38 b39 b72
  have b71 : v 71 := u7x0 (d11198 v h) b72 (neg2 b41) b69 b38 (neg2 b25) (neg2 b33)
  have b225 : ¬ v 225 := u10x1 (d11351 v h) (neg2 b116) (neg2 b75) (neg2 b18) b57 b221 b3 b39 b38 (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d11389 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 62 ∨ ¬ v 59 ∨ ¬ v 35 ∨ v 39 ∨ v 57 ∨ v 3 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b34 : v 34 := u5x0 h.g15.c1868 b69 b38 b39 (neg2 b84)
  have b58 : ¬ v 58 := u4x2 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b59)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b95 : ¬ v 95 := u5x3 h.g20.c2839 b58 b69 b62 b72
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d11390 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 17 ∨ ¬ v 75 ∨ v 57 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u5x0 (d11387 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b3 : ¬ v 3 := u4x0 h.g2.c229 (neg2 b12) (neg2 b25) (neg2 b30)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b49 : ¬ v 49 := u5x0 (d11373 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b114 : ¬ v 114 := u4x0 (d11248 v h) (neg2 b102) (neg2 b74) (neg2 b33)
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1948 b73 b38 b39 b76
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b59 : v 59 := u9x0 (d11388 v h) b39 b17 (neg2 b75) b57 b76 b73 (neg2 b25) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b59)
  have b116 : ¬ v 116 := u8x0 (d11389 v h) b62 (neg2 b59) (neg2 b35) b39 b57 b3 b38
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  exact u4x4 (d7895 v h) b76 b11 b5 b13

theorem d11391 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 75 ∨ v 57 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u5x0 (d11387 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b49 : ¬ v 49 := u5x0 (d11373 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b3 : ¬ v 3 := u4x0 h.g2.c229 (neg2 b12) (neg2 b25) (neg2 b30)
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b114 : ¬ v 114 := u4x0 (d11248 v h) (neg2 b102) (neg2 b74) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b39 : v 39 := u8x0 (d11390 v h) b17 (neg2 b75) b57 b76 b73 (neg2 b25) (neg2 b33)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b43 : v 43 := u7x1 (d11200 v h) (neg2 b39) (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11243 v h) (neg2 b41) (neg2 b39) b76 b73 (neg2 b25) (neg2 b33)
  have b35 : ¬ v 35 := u4x1 h.g7.c618 (neg2 b33) (neg2 b41) (neg2 b43)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b42 : v 42 := u5x0 h.g17.c2192 b69 b46 b47 b72
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b26 : ¬ v 26 := u4x1 h.g6.c533 (neg2 b25) (neg2 b41) (neg2 b42)
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b11 : v 11 := u12x1 (d11057 v h) b189 (neg2 b30) b26 (neg2 b116) b38 b3 b35 b76 b73 (neg2 b25) (neg2 b33)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d11392 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 41 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u5x0 (d11387 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b3 : ¬ v 3 := u4x0 h.g2.c229 (neg2 b12) (neg2 b25) (neg2 b30)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b114 : ¬ v 114 := u4x0 (d11248 v h) (neg2 b102) (neg2 b74) (neg2 b33)
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u8x2 (d11359 v h) (neg2 b17) (neg2 b30) b38 b76 b73 (neg2 b25) (neg2 b33)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b43 : v 43 := u7x1 (d11200 v h) (neg2 b39) (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11243 v h) (neg2 b41) (neg2 b39) b76 b73 (neg2 b25) (neg2 b33)
  have b72 : v 72 := u5x4 h.g17.c2192 b42 b69 b46 b47
  have b35 : ¬ v 35 := u4x1 h.g7.c618 (neg2 b33) (neg2 b41) (neg2 b43)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d11393 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u5x0 (d11387 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b3 : ¬ v 3 := u4x0 h.g2.c229 (neg2 b12) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b49 : ¬ v 49 := u5x0 (d11373 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b17 : ¬ v 17 := u6x0 (d11392 v h) (neg2 b41) b76 b73 (neg2 b25) (neg2 b33)
  have b75 : ¬ v 75 := u7x1 (d11391 v h) b17 b57 b76 b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1942 b73 b38 b75 b76
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  exact u4x4 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41) (neg2 b43)

theorem d11394 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 62 ∨ ¬ v 57 ∨ v 38 ∨ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u5x0 h.g16.c1942 b73 b38 b75 b76
  have b59 : v 59 := u5x0 h.g21.c2917 b73 b62 b75 b76
  exact u4x4 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57) (neg2 b59)

theorem d11395 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 35 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u5x0 (d11387 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b57 : v 57 := u5x0 (d11393 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b46 : ¬ v 46 := u8x0 (d11233 v h) (neg2 b41) b59 (neg2 b57) b27 b76 b73 (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b47 : ¬ v 47 := u4x1 h.g8.c734 (neg2 b41) (neg2 b57) (neg2 b63)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d11397 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 35 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : ¬ v 41 := u6x0 (d11395 v h) (neg2 b35) b76 b73 (neg2 b25) (neg2 b33)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b57 : v 57 := u5x0 (d11393 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u5x0 (d11387 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b3 : ¬ v 3 := u4x0 h.g2.c229 (neg2 b12) (neg2 b25) (neg2 b30)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b71 : v 71 := u7x0 (d11222 v h) b72 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b4 : ¬ v 4 := u10x1 (d11224 v h) b72 (neg2 b57) (neg2 b35) b69 b38 b76 b73 (neg2 b25) (neg2 b33)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11398 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b57 : v 57 := u5x0 (d11393 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u5x0 (d11387 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b75 : v 75 := u7x0 (d11394 v h) b62 (neg2 b57) b38 b76 b73 (neg2 b33)
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b3 : ¬ v 3 := u4x0 h.g2.c229 (neg2 b12) (neg2 b25) (neg2 b30)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b114 : ¬ v 114 := u4x0 (d11248 v h) (neg2 b102) (neg2 b74) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b39 : ¬ v 39 := u7x0 (d11223 v h) b59 (neg2 b57) b76 b73 (neg2 b25) (neg2 b33)
  have b63 : v 63 := u5x3 h.g21.c2923 b59 b73 b62 b76
  have b17 : ¬ v 17 := u8x0 (d11359 v h) (neg2 b30) b39 b38 b76 b73 (neg2 b25) (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : ¬ v 116 := u6x0 (d11397 v h) (neg2 b35) b76 b73 (neg2 b25) (neg2 b33)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  exact u4x4 (d7895 v h) b76 b11 b5 b13

theorem d11399 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : v 57 := u5x0 (d11393 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b35 : ¬ v 35 := u5x0 (d11398 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b59 : v 59 := u7x1 (d11223 v h) (neg2 b39) (neg2 b57) b76 b73 (neg2 b25) (neg2 b33)
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u5x0 (d11387 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b3 : ¬ v 3 := u4x0 h.g2.c229 (neg2 b12) (neg2 b25) (neg2 b30)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b49 : ¬ v 49 := u5x0 (d11373 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b41 : ¬ v 41 := u7x1 (d11243 v h) (neg2 b1) (neg2 b39) b76 b73 (neg2 b25) (neg2 b33)
  have b225 : v 225 := u6x2 (d11236 v h) (neg2 b1) (neg2 b59) (neg2 b57) b35 b153
  exact u4x4 (d7991 v h) (neg2 b225) b3 b49 b41

theorem d11400 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 73 ∨ ¬ v 33 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b27 : ¬ v 27 := u5x0 (d11084 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b12 : v 12 := u5x0 (d11304 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b49 : ¬ v 49 := u5x0 (d11373 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b38 : ¬ v 38 := u5x0 (d11381 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u5x0 (d11387 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b74 : v 74 := u5x2 h.g14.c1686 b27 b73 b31 b76
  have b3 : ¬ v 3 := u4x0 h.g2.c229 (neg2 b12) (neg2 b25) (neg2 b30)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u4x0 (d11248 v h) (neg2 b102) (neg2 b74) (neg2 b33)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b57 : v 57 := u5x0 (d11393 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b75 : v 75 := u7x0 (d11394 v h) b62 (neg2 b57) b38 b76 b73 (neg2 b33)
  have b35 : ¬ v 35 := u5x0 (d11398 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b59 : v 59 := u7x1 (d11223 v h) (neg2 b39) (neg2 b57) b76 b73 (neg2 b25) (neg2 b33)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b1 : ¬ v 1 := u5x0 (d11399 v h) b76 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b71 : v 71 := u7x0 (d11222 v h) b72 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b19 : ¬ v 19 := u4x1 h.g5.c484 (neg2 b18) (neg2 b58) (neg2 b59)
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b11 : v 11 := u12x1 (d11057 v h) b189 (neg2 b30) b26 (neg2 b116) b38 b3 b35 b76 b73 (neg2 b25) (neg2 b33)
  have b22 : ¬ v 22 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b21)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b5 : ¬ v 5 := u4x0 h.g0.c16 (neg2 b11) (neg2 b6) (neg2 b12)
  have b163 : v 163 := u5x2 h.g42.c5641 b22 b38 b199 b62
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d11401 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 75 ∨ v 72 ∨ ¬ v 17 ∨ v 69 ∨ v 63 ∨ ¬ v 57 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b58 : v 58 := u5x0 h.g20.c2842 b69 b62 b63 b72
  have b18 : v 18 := u5x0 h.g12.c1376 b69 b22 (neg2 b75) b72
  exact u4x4 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57) (neg2 b58)

theorem d11402 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 38 ∨ v 49 ∨ v 3 ∨ v 185 ∨ ¬ v 39 ∨ v 27 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b75 : v 75 := u5x3 h.g16.c1943 b35 b73 b38 (neg2 b84)
  have b71 : v 71 := u7x0 (d11222 v h) b72 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b30 : ¬ v 30 := u8x0 (d11401 v h) (neg2 b75) b72 (neg2 b17) b69 b63 (neg2 b57) (neg2 b25)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b26 : v 26 := u5x0 h.g14.c1623 b69 b30 b31 b72
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b64 : ¬ v 64 := u4x3 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b15 : v 15 := u5x0 h.g44.c6129 b40 b153 b189 b64
  have b2 : v 2 := u5x0 h.g35.c4431 b34 (neg2 b158) b189 b58
  exact u4x4 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26) (neg2 b32)

theorem d11403 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 49 ∨ v 3 ∨ v 1 ∨ ¬ v 39 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b116 : ¬ v 116 := u12x0 (d11402 v h) b38 b49 b3 b185 (neg2 b39) b27 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b40 : v 40 := u5x4 h.g16.c1947 b35 b73 b38 (neg2 b83)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b72 : v 72 := u7x1 (d11222 v h) b71 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b10 : v 10 := u5x1 h.g10.c1094 b3 (neg2 b70) b67 (neg2 b72)
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b78 : ¬ v 78 := u5x2 h.g14.c1697 b27 b73 b31 b32
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b60 : v 60 := u5x0 h.g22.c3060 b61 b62 b63 b64
  have b58 : v 58 := u5x0 h.g20.c2844 b69 b62 b63 b64
  have b36 : ¬ v 36 := u4x1 h.g8.c675 (neg2 b33) (neg2 b57) (neg2 b60)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b111 : ¬ v 111 := u3x0 h.g22.c3180 (neg2 b83) b36
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  exact u3x3 h.g25.c3462 (neg2 b154) (neg2 b77) b26

theorem d11404 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 3 ∨ v 1 ∨ ¬ v 39 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b64 : ¬ v 64 := u4x3 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57)
  have b58 : v 58 := u5x0 h.g20.c2844 b69 b62 b63 b64
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b10 : v 10 := u5x1 h.g10.c1094 b3 (neg2 b70) b67 (neg2 b72)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b60 : v 60 := u5x0 h.g21.c3042 b61 b78 b63 b64
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b36 : ¬ v 36 := u4x1 h.g8.c675 (neg2 b33) (neg2 b57) (neg2 b60)
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b77 : v 77 := u5x1 h.g16.c2010 b36 b78 (neg2 b83) b40
  exact u3x3 h.g25.c3462 (neg2 b154) (neg2 b77) b26

theorem d11405 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 55 ∨ v 51 ∨ ¬ v 49 ∨ v 31 ∨ v 27 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b56 : ¬ v 56 := u4x3 h.g7.c651 (neg2 b33) (neg2 b40) (neg2 b49)
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b54 : v 54 := u5x2 h.g19.c2600 b51 b73 b55 b56
  exact u4x4 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49) (neg2 b54)

end Cached8101.EightSquare
