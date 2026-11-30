import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup12

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d11671 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 38 ∨ v 6 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b39 : v 39 := u8x0 (d11668 v h) b6 b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b3 : v 3 := u8x0 (d11669 v h) b6 b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b16 : v 16 := u5x4 h.g10.c1137 b6 b73 b12 b14
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b27 : v 27 := u5x0 h.g15.c1706 b73 b30 b31 b32
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b17 : ¬ v 17 := u8x0 (d11670 v h) (neg2 b75) (neg2 b38) b14 (neg2 b39) (neg2 b76) b105 (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b74 : ¬ v 74 := u5x3 (d11505 v h) b17 (neg2 b75) b113 (neg2 b76)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b83 : ¬ v 83 := u5x3 h.g16.c1929 b35 b73 b74 b40
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b232 : ¬ v 232 := u3x0 h.g31.c3968 (neg2 b82) b35
  have b160 : ¬ v 160 := u3x0 h.g26.c3504 (neg2 b82) b35
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b69 : v 69 := u5x1 h.g14.c1619 b26 b30 b71 b32
  have b29 : v 29 := u5x1 h.g14.c1679 b26 b30 b31 b32
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b199 : ¬ v 199 := u7x5 (d11410 v h) b6 (neg2 b70) b198 b19 b195 b105
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d11672 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 6 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : v 39 := u8x0 (d11668 v h) b6 b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b3 : v 3 := u8x0 (d11669 v h) b6 b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b16 : v 16 := u5x4 h.g10.c1137 b6 b73 b12 b14
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b27 : v 27 := u5x0 h.g15.c1706 b73 b30 b31 b32
  have b75 : ¬ v 75 := u9x0 (d11671 v h) (neg2 b38) b6 b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : v 74 := u5x2 h.g16.c1926 b35 b73 b75 b40
  have b82 : ¬ v 82 := u5x2 h.g16.c1935 b35 b73 b75 b40
  have b49 : ¬ v 49 := u9x0 (d11660 v h) (neg2 b27) (neg2 b16) (neg2 b3) b75 (neg2 b38) b73 (neg2 b25) (neg2 b33)
  have b41 : ¬ v 41 := u9x0 (d11662 v h) (neg2 b27) b75 (neg2 b16) (neg2 b3) (neg2 b38) b73 (neg2 b25) (neg2 b33)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b144 : v 144 := u4x0 h.g42.c5747 b180 b216 b252
  have b141 : ¬ v 141 := u3x0 h.g25.c3377 (neg2 b69) b14
  exact u4x4 h.g25.c3399 (neg2 b144) b141 b142 b143

theorem d11673 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 215 ∨ v 179 ∨ v 251 ∨ v 143 ∨ v 23 ∨ v 14 ∨ v 249 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b141 : ¬ v 141 := u3x0 h.g25.c3377 (neg2 b69) b14
  have b177 : ¬ v 177 := u3x0 h.g27.c3609 (neg2 b69) b14
  have b213 : ¬ v 213 := u3x0 h.g30.c3841 (neg2 b69) b14
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d11675 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 235 ∨ v 161 ∨ v 198 ∨ v 162 ∨ v 32 ∨ v 19 ∨ ¬ v 70 ∨ ¬ v 17 ∨ v 31 ∨ v 6 ∨ v 30 ∨ v 105 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b69 : v 69 := u5x1 h.g14.c1619 b26 b30 b71 b32
  have b29 : v 29 := u5x1 h.g14.c1679 b26 b30 b31 b32
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u7x5 (d11410 v h) b6 (neg2 b70) b198 b19 b195 b105
  exact u5x5 h.g40.c5314 b21 b37 b163 b199 b235

theorem d11676 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 125 ∨ ¬ v 75 ∨ v 38 ∨ ¬ v 3 ∨ ¬ v 39 ∨ v 6 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b102 : v 102 := u9x0 (d11673 v h) b215 b179 b251 b143 b23 b14 b249 b105
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b232 : ¬ v 232 := u3x0 h.g31.c3965 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b27 : v 27 := u9x4 (d11620 v h) (neg2 b39) b6 b30 (neg2 b3) (neg2 b70) b73 (neg2 b25) (neg2 b33)
  have b16 : v 16 := u5x4 h.g10.c1128 b6 b73 (neg2 b70) b14
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b26 : v 26 := u15x0 (d11675 v h) b235 b161 b198 b162 b32 b19 (neg2 b70) (neg2 b17) b31 b6 b30 b105 (neg2 b25) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b69 : v 69 := u5x1 h.g15.c1863 b34 b38 b71 b40
  have b37 : v 37 := u5x1 h.g16.c1917 b34 b38 b71 b40
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b199 : ¬ v 199 := u7x5 (d11410 v h) b6 (neg2 b70) b198 b19 b195 b105
  exact u5x5 h.g40.c5260 b21 b127 b163 b199 b235

theorem d11677 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b39 : v 39 := u8x0 (d11668 v h) b6 b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b3 : v 3 := u8x0 (d11669 v h) b6 b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b38 : ¬ v 38 := u8x0 (d11672 v h) b6 b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1947 b35 b73 b38 b40
  have b75 : v 75 := u5x3 h.g16.c1944 b35 b73 b38 b40
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b17 : ¬ v 17 := u12x0 (d11676 v h) b125 (neg2 b75) b38 (neg2 b3) (neg2 b39) b6 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b74 : ¬ v 74 := u5x3 (d11505 v h) b17 (neg2 b75) b113 (neg2 b76)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b16 : v 16 := u5x4 h.g10.c1119 b6 b73 b74 b14
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b232 : ¬ v 232 := u3x0 h.g31.c3968 (neg2 b82) b35
  have b160 : ¬ v 160 := u3x0 h.g26.c3504 (neg2 b82) b35
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b27 : v 27 := u5x0 h.g15.c1706 b73 b30 b31 b32
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b69 : v 69 := u5x1 h.g14.c1619 b26 b30 b71 b32
  have b29 : v 29 := u5x1 h.g14.c1679 b26 b30 b31 b32
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b199 : ¬ v 199 := u7x5 (d11410 v h) b6 (neg2 b70) b198 b19 b195 b105
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d11678 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 69 ∨ v 250 ∨ v 142 ∨ v 214 ∨ v 178 ∨ v 14 ∨ v 249 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b213 : ¬ v 213 := u3x0 h.g30.c3841 (neg2 b69) b14
  have b177 : ¬ v 177 := u3x0 h.g27.c3609 (neg2 b69) b14
  have b141 : ¬ v 141 := u3x0 h.g25.c3377 (neg2 b69) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d11679 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 78 ∨ v 26 ∨ v 16 ∨ v 80 ∨ v 27 ∨ v 14 ∨ ¬ v 3 ∨ v 31 ∨ ¬ v 70 ∨ v 17 ∨ v 30 ∨ v 113 ∨ v 40 ∨ v 249 ∨ ¬ v 76 ∨ v 105 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b8 : v 8 := u5x0 h.g11.c1236 (neg2 b69) (neg2 b70) b14 b16
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b72 : ¬ v 72 := u8x0 (d11678 v h) (neg2 b69) b250 b142 b214 b178 b14 b249
  have b77 : ¬ v 77 := u5x1 h.g14.c1650 b26 b30 b31 b72
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b83 : ¬ v 83 := u5x3 h.g16.c2010 b36 b77 b78 b40
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : ¬ v 74 := u5x1 (d10984 v h) b17 b115 (neg2 b76) b113
  exact u2x2 h.g22.c3135 (neg2 b106) b74

theorem d11680 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 78 ∨ v 80 ∨ v 27 ∨ v 14 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 17 ∨ v 113 ∨ ¬ v 76 ∨ v 105 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b83 : ¬ v 83 := u3x1 h.g22.c3180 (neg2 b111) b36
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  exact u5x5 (d10984 v h) b17 (neg2 b74) b115 (neg2 b76) b113

theorem d11682 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 213 ∨ v 141 ∨ v 177 ∨ v 250 ∨ v 142 ∨ v 214 ∨ v 178 ∨ v 14 ∨ v 249 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b141 : ¬ v 141 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d11684 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 38 ∨ v 75 ∨ ¬ v 32 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  exact u5x5 h.g18.c2269 b43 b73 b46 b75 b48

theorem d11685 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 32 ∨ ¬ v 3 ∨ v 17 ∨ ¬ v 6 ∨ v 35 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b38 : v 38 := u5x2 h.g16.c1947 b35 b73 (neg2 b83) b40
  have b41 : ¬ v 41 := u9x0 (d11684 v h) (neg2 b38) b75 (neg2 b32) (neg2 b3) (neg2 b6) b73 (neg2 b25) (neg2 b33)
  have b49 : v 49 := u4x2 (d8019 v h) b41 b57 b17
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49)
  exact u5x5 h.g19.c2594 b51 b73 b54 b75 b56

theorem d11686 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 39 ∨ ¬ v 102 ∨ ¬ v 70 ∨ v 17 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b6 : v 6 := u7x0 (d11677 v h) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b80 : ¬ v 80 := u5x4 h.g15.c1705 b27 b73 b30 b31
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b115 : ¬ v 115 := u10x0 (d11685 v h) (neg2 b32) (neg2 b3) b17 (neg2 b6) b35 b40 b73 (neg2 b25) (neg2 b33)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b69 : ¬ v 69 := u18x0 (d11679 v h) b78 b26 b16 b80 b27 b14 (neg2 b3) b31 (neg2 b70) b17 b30 b113 b40 b249 (neg2 b76) b105 (neg2 b33)
  have b77 : v 77 := u12x0 (d11680 v h) b78 b80 b27 b14 (neg2 b3) (neg2 b70) b17 b113 (neg2 b76) b105 (neg2 b33)
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b177 : ¬ v 177 := u3x0 h.g27.c3611 (neg2 b77) b31
  have b141 : ¬ v 141 := u3x0 h.g25.c3379 (neg2 b77) b31
  have b213 : ¬ v 213 := u3x0 h.g30.c3843 (neg2 b77) b31
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d11687 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 159 ∨ v 195 ∨ v 197 ∨ v 161 ∨ ¬ v 74 ∨ v 17 ∨ v 57 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u4x4 (d7995 v h) b17 b163 b199 b57

theorem d11688 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 14 ∨ v 27 ∨ v 142 ∨ ¬ v 21 ∨ ¬ v 18 ∨ ¬ v 74 ∨ v 71 ∨ ¬ v 83 ∨ v 3 ∨ v 31 ∨ ¬ v 70 ∨ v 17 ∨ ¬ v 6 ∨ v 35 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b177 : ¬ v 177 := u3x0 h.g27.c3611 (neg2 b77) b31
  have b141 : ¬ v 141 := u3x0 h.g25.c3379 (neg2 b77) b31
  have b213 : ¬ v 213 := u3x0 h.g30.c3843 (neg2 b77) b31
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  have b26 : v 26 := u5x0 h.g14.c1617 b69 b30 b71 b72
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b19 : v 19 := u9x0 (d11687 v h) b159 b195 b197 b161 (neg2 b74) b17 b57 (neg2 b76)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b68 : v 68 := u5x4 h.g10.c1099 b3 b10 (neg2 b70) b14
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11689 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 8 ∨ v 77 ∨ v 78 ∨ v 80 ∨ ¬ v 6 ∨ v 35 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b20 : ¬ v 20 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b23 : v 23 := u5x3 h.g13.c1443 b20 b77 b78 (neg2 b76)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d11690 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 36 ∨ v 77 ∨ v 78 ∨ v 80 ∨ ¬ v 39 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g7.c647 (neg2 b33) (neg2 b36) (neg2 b49)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d11691 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 27 ∨ ¬ v 18 ∨ v 3 ∨ ¬ v 39 ∨ ¬ v 70 ∨ v 17 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b80 : ¬ v 80 := u5x4 h.g15.c1705 b27 b73 b30 b31
  have b82 : ¬ v 82 := u5x2 h.g16.c1938 b35 b73 (neg2 b83) b40
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b74 : v 74 := u5x2 h.g16.c1929 b35 b73 (neg2 b83) b40
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b38 : v 38 := u5x2 h.g16.c1947 b35 b73 (neg2 b83) b40
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b6 : v 6 := u7x0 (d11677 v h) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b77 : ¬ v 77 := u19x0 (d11688 v h) b14 b27 b142 (neg2 b21) (neg2 b18) (neg2 b74) b71 (neg2 b83) b3 b31 (neg2 b70) b17 (neg2 b6) b35 b30 b73 (neg2 b25) (neg2 b33)
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b36 : v 36 := u5x0 h.g16.c2010 b77 b78 (neg2 b83) b40
  have b19 : ¬ v 19 := u8x0 (d11689 v h) (neg2 b8) b77 b78 b80 (neg2 b6) b35 (neg2 b76)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b49 : ¬ v 49 := u7x0 (d11690 v h) (neg2 b36) b77 b78 b80 (neg2 b39) (neg2 b33)
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g7.c619 (neg2 b33) (neg2 b36) (neg2 b41)
  exact u5x5 h.g18.c2354 b44 b77 b46 b47 b80

theorem d11692 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 78 ∨ v 80 ∨ ¬ v 38 ∨ ¬ v 83 ∨ v 3 ∨ ¬ v 39 ∨ v 40 ∨ v 57 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u5x0 h.g16.c2010 b77 b78 (neg2 b83) b40
  have b49 : ¬ v 49 := u7x0 (d11690 v h) (neg2 b36) b77 b78 b80 (neg2 b39) (neg2 b33)
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g7.c619 (neg2 b33) (neg2 b36) (neg2 b41)
  exact u5x5 h.g18.c2354 b44 b77 b46 b47 b80

theorem d11693 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 18 ∨ v 3 ∨ ¬ v 39 ∨ ¬ v 70 ∨ v 17 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b38 : v 38 := u5x2 h.g16.c1947 b35 b73 (neg2 b83) b40
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b74 : v 74 := u5x2 h.g16.c1929 b35 b73 (neg2 b83) b40
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b6 : v 6 := u7x0 (d11677 v h) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b80 : ¬ v 80 := u5x4 h.g15.c1705 b27 b73 b30 b31
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b14 : v 14 := u13x0 (d11691 v h) b27 (neg2 b18) b3 (neg2 b39) (neg2 b70) b17 b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b77 : v 77 := u10x0 (d11692 v h) b78 b80 (neg2 b38) (neg2 b83) b3 (neg2 b39) b40 b57 (neg2 b33)
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b19 : v 19 := u9x0 (d11687 v h) b159 b195 b197 b161 (neg2 b74) b17 b57 (neg2 b76)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b23 : ¬ v 23 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  exact u6x6 (d11585 v h) (neg2 b74) b13 b215 b179 b251 b23

theorem d11694 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 18 ∨ v 3 ∨ v 31 ∨ v 35 ∨ v 30 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b26 : ¬ v 26 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b27)
  exact u8x8 (d11049 v h) b26 b31 b30 (neg2 b5) b3 (neg2 b27) (neg2 b25) (neg2 b33)

theorem d11695 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 27 ∨ v 225 ∨ ¬ v 21 ∨ v 223 ∨ ¬ v 74 ∨ ¬ v 83 ∨ v 67 ∨ v 3 ∨ v 31 ∨ ¬ v 102 ∨ ¬ v 70 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u8x0 (d11049 v h) b31 b30 (neg2 b5) b3 (neg2 b27) (neg2 b25) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b50 : v 50 := u5x3 h.g34.c4426 b2 b34 b153 b225
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b49 : ¬ v 49 := u9x1 (d11594 v h) (neg2 b26) (neg2 b74) b223 b153 b2 b73 (neg2 b25) (neg2 b33)
  have b53 : ¬ v 53 := u4x3 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b68 : v 68 := u5x4 h.g19.c2466 b49 b53 b66 b67
  exact u3x3 h.g25.c3483 (neg2 b157) (neg2 b68) b2

theorem d11696 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 102 ∨ ¬ v 70 ∨ v 17 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b6 : v 6 := u7x0 (d11677 v h) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b3 : ¬ v 3 := u11x0 (d11686 v h) (neg2 b39) (neg2 b102) (neg2 b70) b17 b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b74 : v 74 := u5x2 h.g16.c1929 b35 b73 (neg2 b83) b40
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b27 : v 27 := u12x0 (d11693 v h) (neg2 b18) b3 (neg2 b39) (neg2 b70) b17 b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b19 : ¬ v 19 := u9x0 (d11694 v h) (neg2 b27) (neg2 b18) b3 b31 b35 b30 (neg2 b25) (neg2 b33)
  have b5 : ¬ v 5 := u17x0 (d11695 v h) (neg2 b27) b225 (neg2 b21) b223 (neg2 b74) (neg2 b83) b67 b3 b31 (neg2 b102) (neg2 b70) (neg2 b6) b30 b73 (neg2 b25) (neg2 b33)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  exact u9x9 (d11687 v h) b19 b159 b195 b197 b161 (neg2 b74) b17 b57 (neg2 b76)

theorem d11697 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 27 ∨ v 223 ∨ ¬ v 83 ∨ v 67 ∨ ¬ v 74 ∨ ¬ v 102 ∨ ¬ v 70 ∨ v 17 ∨ ¬ v 6 ∨ v 35 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b19 : ¬ v 19 := u9x0 (d11694 v h) (neg2 b27) (neg2 b18) b3 b31 b35 b30 (neg2 b25) (neg2 b33)
  have b5 : ¬ v 5 := u17x0 (d11695 v h) (neg2 b27) b225 (neg2 b21) b223 (neg2 b74) (neg2 b83) b67 b3 b31 (neg2 b102) (neg2 b70) (neg2 b6) b30 b73 (neg2 b25) (neg2 b33)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  exact u9x9 (d11687 v h) b19 b159 b195 b197 b161 (neg2 b74) b17 b57 (neg2 b76)

theorem d11698 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 197 ∨ v 161 ∨ ¬ v 74 ∨ v 17 ∨ v 35 ∨ v 57 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  exact u9x9 (d11687 v h) b19 b159 b195 b197 b161 (neg2 b74) b17 b57 (neg2 b76)

theorem d11699 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 67 ∨ ¬ v 115 ∨ ¬ v 74 ∨ v 39 ∨ ¬ v 102 ∨ ¬ v 70 ∨ v 17 ∨ ¬ v 6 ∨ v 35 ∨ v 30 ∨ v 185 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b5 : v 5 := u8x0 (d11698 v h) b197 b161 (neg2 b74) b17 b35 b57 (neg2 b76)
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b31 : v 31 := u15x0 (d11697 v h) (neg2 b27) b223 (neg2 b83) b67 (neg2 b74) (neg2 b102) (neg2 b70) b17 (neg2 b6) b35 b30 b73 (neg2 b25) (neg2 b33)
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  have b55 : v 55 := u5x3 h.g43.c5808 b13 b39 b153 b225
  have b189 : v 189 := u5x3 h.g42.c5802 b13 b39 b153 b225
  have b49 : ¬ v 49 := u4x2 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b55)
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  exact u2x2 h.g28.c3673 (neg2 b187) b91

theorem d11700 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 31 ∨ v 3 ∨ ¬ v 32 ∨ ¬ v 5 ∨ v 225 ∨ v 186 ∨ ¬ v 115 ∨ ¬ v 38 ∨ v 188 ∨ v 185 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b43 : v 43 := u5x0 h.g18.c2275 b73 b46 b47 b48
  have b42 : v 42 := u5x0 h.g17.c2194 b69 b46 b47 b48
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b34 : ¬ v 34 := u4x1 h.g7.c617 (neg2 b33) (neg2 b41) (neg2 b42)
  exact u5x5 h.g34.c4420 b2 b34 b153 b189 b225

theorem d11701 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 3 ∨ ¬ v 32 ∨ ¬ v 5 ∨ v 225 ∨ v 186 ∨ ¬ v 115 ∨ ¬ v 38 ∨ v 39 ∨ v 188 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b49 : v 49 := u14x0 (d11700 v h) (neg2 b31) b3 (neg2 b32) (neg2 b5) b225 b186 (neg2 b115) (neg2 b38) b188 b185 b73 (neg2 b25) (neg2 b33)
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b15 : v 15 := u5x0 h.g44.c6133 b40 b153 b56 b225
  have b13 : v 13 := u5x0 h.g43.c5808 b39 b153 b55 b225
  exact u4x4 h.g1.c84 (neg2 b13) (neg2 b15) (neg2 b31) (neg2 b32)

theorem d11702 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 31 ∨ ¬ v 158 ∨ v 71 ∨ v 69 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 83 ∨ v 75 ∨ ¬ v 38 ∨ ¬ v 70 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49)
  have b50 : v 50 := u5x0 h.g19.c2513 b69 b54 b71 b56
  have b51 : v 51 := u5x0 h.g19.c2594 b73 b54 b75 b56
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b4 : ¬ v 4 := u4x0 h.g3.c316 (neg2 b6) (neg2 b50) (neg2 b51)
  have b26 : ¬ v 26 := u4x1 h.g6.c561 (neg2 b25) (neg2 b49) (neg2 b50)
  have b2 : ¬ v 2 := u4x0 h.g1.c148 (neg2 b5) (neg2 b50) (neg2 b51)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11703 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 70 ∨ v 17 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b6 : v 6 := u7x0 (d11677 v h) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b39 : ¬ v 39 := u10x0 (d11696 v h) (neg2 b102) (neg2 b70) b17 b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u5x2 h.g16.c1950 b35 b73 b39 b40
  have b74 : v 74 := u5x2 h.g16.c1932 b35 b73 b39 b40
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b75 : ¬ v 75 := u5x1 (d11505 v h) b17 b113 (neg2 b74) (neg2 b76)
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b5 : v 5 := u8x0 (d11698 v h) b197 b161 (neg2 b74) b17 b35 b57 (neg2 b76)
  have b27 : ¬ v 27 := u15x0 (d11699 v h) b67 (neg2 b115) (neg2 b74) b39 (neg2 b102) (neg2 b70) b17 (neg2 b6) b35 b30 b185 b73 (neg2 b25) (neg2 b33)
  have b32 : v 32 := u5x4 h.g14.c1700 b27 b73 b30 b75
  have b3 : ¬ v 3 := u10x2 (d11685 v h) (neg2 b115) (neg2 b32) b17 (neg2 b6) b35 b40 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b31 : ¬ v 31 := u14x0 (d11701 v h) b3 (neg2 b32) (neg2 b5) b225 b186 (neg2 b115) (neg2 b38) b39 b188 b40 b73 (neg2 b25) (neg2 b33)
  have b49 : ¬ v 49 := u16x0 (d11702 v h) b31 (neg2 b158) b71 b69 (neg2 b32) (neg2 b5) (neg2 b83) b75 (neg2 b38) (neg2 b70) (neg2 b6) b30 b73 (neg2 b25) (neg2 b33)
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b42 : v 42 := u5x0 h.g17.c2188 b69 b46 b71 b48
  have b43 : v 43 := u5x0 h.g18.c2269 b73 b46 b75 b48
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b34 : ¬ v 34 := u4x1 h.g7.c617 (neg2 b33) (neg2 b41) (neg2 b42)
  exact u5x5 h.g34.c4420 b2 b34 b153 b189 b225

theorem d11704 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 17 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u7x0 (d11677 v h) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b75 : ¬ v 75 := u5x1 (d11505 v h) b17 b113 (neg2 b74) (neg2 b76)
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b32 : v 32 := u5x4 h.g14.c1700 b27 b73 b30 b75
  exact u10x10 (d11685 v h) (neg2 b115) (neg2 b32) (neg2 b3) b17 (neg2 b6) b35 b40 b73 (neg2 b25) (neg2 b33)

theorem d11705 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 35 ∨ ¬ v 33 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b102 : v 102 := u8x0 (d11704 v h) b17 b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  exact u9x9 (d11703 v h) (neg2 b102) (neg2 b70) b17 b35 b30 b40 b73 (neg2 b25) (neg2 b33)

theorem d11706 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 24 ∨ ¬ v 32 ∨ v 235 ∨ v 197 ∨ v 196 ∨ v 198 ∨ v 40 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : v 199 := u5x3 h.g44.c6289 b24 b40 b163 b235
  have b56 : v 56 := u5x3 h.g44.c6295 b24 b40 b163 b235
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b49 : ¬ v 49 := u4x2 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b56)
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d11707 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 235 ∨ ¬ v 38 ∨ v 197 ∨ v 161 ∨ ¬ v 83 ∨ v 196 ∨ v 160 ∨ ¬ v 3 ∨ v 27 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 6 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b163 : v 163 := u9x0 (d11706 v h) b24 (neg2 b32) b235 b197 b196 b198 b40 (neg2 b25)
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b77 : ¬ v 77 := u3x1 h.g26.c3495 (neg2 b159) b27
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b36 : v 36 := u5x0 h.g16.c2010 b77 b78 (neg2 b83) b40
  have b75 : v 75 := u9x2 (d11684 v h) (neg2 b41) (neg2 b38) (neg2 b32) (neg2 b3) (neg2 b6) b73 (neg2 b25) (neg2 b33)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b33) (neg2 b36)
  exact u5x5 h.g13.c1458 b20 b77 b22 (neg2 b75) (neg2 b76)

theorem d11708 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 3 ∨ v 27 ∨ v 78 ∨ ¬ v 74 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u7x0 (d11705 v h) b35 (neg2 b33) b30 b40 b73 (neg2 b25)
  have b6 : v 6 := u7x0 (d11677 v h) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b38 : v 38 := u5x2 h.g16.c1947 b35 b73 (neg2 b83) b40
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b32 : ¬ v 32 := u17x0 (d11707 v h) b235 (neg2 b38) b197 b161 (neg2 b83) b196 b160 (neg2 b3) b27 b78 (neg2 b17) (neg2 b6) b40 b73 (neg2 b25) (neg2 b33)
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  exact u11x11 (d11508 v h) b27 b113 (neg2 b74) b32 b40 b247 (neg2 b38) (neg2 b31) b73 (neg2 b25) (neg2 b33)

theorem d11709 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 247 ∨ v 27 ∨ ¬ v 74 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b38 : ¬ v 38 := u11x6 (d11508 v h) b27 b113 (neg2 b74) b32 b40 b247 (neg2 b31) b73 (neg2 b25) (neg2 b33)
  exact u5x5 h.g16.c1950 b35 b73 b38 b39 b40

theorem d11710 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 254 ∨ v 24 ∨ ¬ v 32 ∨ ¬ v 84 ∨ v 232 ∨ v 196 ∨ v 160 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 19 ∨ v 35 ∨ v 40 ∨ v 93 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b163 : v 163 := u9x0 (d11706 v h) b24 (neg2 b32) b235 b197 b196 b198 b40 (neg2 b25)
  have b375 : ¬ v 375 := u2x0 h.g55.c7373 b256
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b48 : v 48 := u5x2 h.g44.c6310 b24 b40 (neg2 b220) b235
  exact u4x4 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41) (neg2 b48)

theorem d11711 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ v 163 ∨ v 80 ∨ v 24 ∨ ¬ v 32 ∨ v 125 ∨ v 232 ∨ v 196 ∨ v 198 ∨ v 234 ∨ v 126 ∨ v 27 ∨ v 124 ∨ v 78 ∨ v 40 ∨ v 231 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : ¬ v 197 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b235 : v 235 := u9x3 (d11706 v h) b163 b24 (neg2 b32) b197 b196 b198 b40 (neg2 b25)
  have b233 : v 233 := u5x3 h.g31.c3987 (neg2 b235) b231 b232 b234
  have b79 : ¬ v 79 := u3x1 h.g31.c3975 (neg2 b233) b27
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d11712 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 139 ∨ v 22 ∨ v 80 ∨ v 16 ∨ v 24 ∨ ¬ v 32 ∨ ¬ v 84 ∨ v 138 ∨ v 125 ∨ v 232 ∨ v 196 ∨ v 198 ∨ v 234 ∨ v 126 ∨ v 4 ∨ v 27 ∨ v 124 ∨ v 78 ∨ v 34 ∨ ¬ v 70 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 231 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b197 : v 197 := u17x0 (d11711 v h) b163 b80 b24 (neg2 b32) b125 b232 b196 b198 b234 b126 b27 b124 b78 b40 b231 (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g28.c3743 (neg2 b197) b27
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b137 : ¬ v 137 := u3x0 h.g24.c3354 (neg2 b77) b30
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b375 : v 375 := u4x3 h.g55.c7381 (neg2 b84) b373 b374
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b256 : v 256 := u2x1 h.g55.c7373 (neg2 b375)
  exact u3x3 h.g49.c6825 (neg2 b308) (neg2 b256) b16

theorem d11713 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 51 ∨ ¬ v 43 ∨ v 272 ∨ ¬ v 7 ∨ ¬ v 163 ∨ v 27 ∨ ¬ v 6 ∨ v 35 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b5 : v 5 := u5x4 (d8291 v h) (neg2 b199) b1 (neg2 b163) b35
  have b240 : v 240 := u5x4 h.g38.c4838 b27 b35 (neg2 b163) (neg2 b199)
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  have b132 : ¬ v 132 := u5x1 h.g38.c4987 b8 b44 b52 (neg2 b240)
  exact u2x2 h.g45.c6496 (neg2 b269) b132

theorem d11714 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 272 ∨ v 265 ∨ v 140 ∨ ¬ v 7 ∨ ¬ v 77 ∨ ¬ v 161 ∨ ¬ v 163 ∨ v 179 ∨ v 152 ∨ v 177 ∨ v 154 ∨ v 211 ∨ v 22 ∨ v 12 ∨ v 16 ∨ v 24 ∨ v 247 ∨ v 229 ∨ v 157 ∨ v 193 ∨ v 120 ∨ v 191 ∨ v 155 ∨ v 227 ∨ v 4 ∨ ¬ v 3 ∨ v 27 ∨ v 119 ∨ v 26 ∨ ¬ v 102 ∨ ¬ v 6 ∨ v 35 ∨ v 30 ∨ v 1 ∨ v 40 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b140 : ¬ v 140 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : v 161 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))))))))
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b209 : ¬ v 209 := u3x0 h.g29.c3818 (neg2 b77) b30
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b43 : v 43 := u3x2 h.g28.c3745 (neg2 b197) (neg2 b87)
  have b51 : v 51 := u3x2 h.g26.c3513 (neg2 b161) (neg2 b91)
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b151 : ¬ v 151 := u3x0 h.g25.c3447 (neg2 b91) b49
  have b199 : ¬ v 199 := u10x0 (d11713 v h) (neg2 b51) (neg2 b43) b272 (neg2 b7) (neg2 b163) b27 (neg2 b6) b35 b1
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b71 : ¬ v 71 := u8x0 (d11143 v h) b140 b245 b209 b211 b247 b176 b12
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b72 : v 72 := u5x4 h.g14.c1644 b26 (neg2 b77) b30 b71
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b42 : ¬ v 42 := u4x0 h.g8.c708 (neg2 b43) (neg2 b50) (neg2 b51)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b48 : v 48 := u5x2 h.g44.c6226 b16 b40 b194 b230
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b56 : ¬ v 56 := u4x3 h.g8.c718 (neg2 b43) (neg2 b48) (neg2 b51)
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b15 : v 15 := u5x0 h.g44.c6133 b40 b153 b56 b225
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  exact u4x4 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43) (neg2 b48)

theorem d11715 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 79 ∨ v 22 ∨ v 80 ∨ ¬ v 3 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 76 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b20 : v 20 := u5x0 h.g13.c1509 b21 b22 b79 (neg2 b76)
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d11716 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 27 ∨ ¬ v 74 ∨ ¬ v 102 ∨ ¬ v 70 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u7x0 (d11705 v h) b35 (neg2 b33) b30 b40 b73 (neg2 b25)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b6 : v 6 := u7x0 (d11677 v h) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b83 : ¬ v 83 := u11x0 (d11708 v h) (neg2 b3) b27 b78 (neg2 b74) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b32 : v 32 := u10x0 (d11709 v h) b247 b27 (neg2 b74) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b75 : ¬ v 75 := u16x0 (d11710 v h) b254 b24 (neg2 b32) (neg2 b84) b232 b196 b160 b198 b234 b162 b19 b35 b40 b93 (neg2 b25)
  have b38 : v 38 := u5x2 h.g16.c1944 b35 b73 b75 b40
  have b80 : ¬ v 80 := u5x4 h.g14.c1699 b27 b73 b30 b75
  have b41 : ¬ v 41 := u9x0 (d11684 v h) (neg2 b38) b75 (neg2 b32) (neg2 b3) (neg2 b6) b73 (neg2 b25) (neg2 b33)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b163 : v 163 := u26x0 (d11712 v h) b139 b22 b80 b16 b24 (neg2 b32) (neg2 b84) b138 b125 b232 b196 b198 b234 b126 b4 b27 b124 b78 b34 (neg2 b70) b35 b30 b40 b231 (neg2 b25)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b79 : ¬ v 79 := u3x1 h.g26.c3511 (neg2 b161) b27
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b209 : ¬ v 209 := u3x0 h.g29.c3818 (neg2 b77) b30
  have b137 : ¬ v 137 := u3x0 h.g24.c3354 (neg2 b77) b30
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b272 : ¬ v 272 := u6x0 (d11165 v h) b309 b19 (neg2 b74) b310 b30
  have b197 : ¬ v 197 := u37x0 (d11714 v h) b272 b265 b140 (neg2 b7) (neg2 b77) (neg2 b161) (neg2 b163) b179 b152 b177 b154 b211 b22 b12 b16 b24 b247 b229 b157 b193 b120 b191 b155 b227 b4 (neg2 b3) b27 b119 b26 (neg2 b102) (neg2 b6) b35 b30 b1 b40 b57
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b71 : ¬ v 71 := u8x0 (d11143 v h) b140 b245 b209 b211 b247 b176 b12
  have b72 : v 72 := u5x4 h.g14.c1644 b26 (neg2 b77) b30 b71
  have b10 : ¬ v 10 := u9x0 (d11715 v h) b79 b22 b80 (neg2 b3) b78 (neg2 b17) (neg2 b76) (neg2 b33)
  have b8 : v 8 := u5x0 h.g12.c1265 b10 b12 b79 (neg2 b72)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b37 : v 37 := u5x1 h.g17.c2061 b36 b78 b79 b40
  have b21 : v 21 := u5x1 h.g13.c1508 b20 b22 b79 b80
  exact u4x4 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33) (neg2 b37)

theorem d11717 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 186 ∨ v 222 ∨ v 3 ∨ v 27 ∨ v 26 ∨ ¬ v 74 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b17 : v 17 := u7x0 (d11705 v h) b35 (neg2 b33) b30 b40 b73 (neg2 b25)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b32 : v 32 := u10x0 (d11709 v h) b247 b27 (neg2 b74) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b179 : ¬ v 179 := u3x0 h.g27.c3628 (neg2 b84) b39
  have b215 : ¬ v 215 := u3x0 h.g30.c3860 (neg2 b84) b39
  have b13 : v 13 := u6x1 (d11585 v h) (neg2 b74) b215 b179 b251 b23
  have b15 : ¬ v 15 := u4x1 h.g1.c84 (neg2 b13) (neg2 b31) (neg2 b32)
  have b56 : v 56 := u5x3 h.g44.c6133 b15 b40 b153 b225
  have b189 : v 189 := u5x3 h.g44.c6127 b15 b40 b153 b225
  have b49 : ¬ v 49 := u4x2 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b56)
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  exact u2x2 h.g28.c3681 (neg2 b188) b92

theorem d11718 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 32 ∨ ¬ v 38 ∨ v 71 ∨ v 69 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  exact u5x5 h.g17.c2188 b42 b69 b46 b71 b48

theorem d11719 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 74 ∨ ¬ v 102 ∨ ¬ v 70 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u7x0 (d11705 v h) b35 (neg2 b33) b30 b40 b73 (neg2 b25)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b3 : ¬ v 3 := u11x0 (d11716 v h) b27 (neg2 b74) (neg2 b102) (neg2 b70) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b116 : ¬ v 116 := u13x0 (d11717 v h) b186 b222 b3 b27 b26 (neg2 b74) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b38 : v 38 := u5x2 h.g16.c1947 b35 b73 (neg2 b83) b40
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  have b41 : ¬ v 41 := u9x0 (d11718 v h) (neg2 b32) (neg2 b38) b71 b69 (neg2 b18) (neg2 b17) (neg2 b25) (neg2 b33)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  exact u5x5 h.g19.c2513 b50 b69 b54 b71 b56

theorem d11720 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 32 ∨ v 3 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 40 ∨ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b38 : v 38 := u5x2 h.g15.c1863 b34 b69 b71 b40
  have b41 : ¬ v 41 := u9x0 (d11718 v h) (neg2 b32) (neg2 b38) b71 b69 (neg2 b18) (neg2 b17) (neg2 b25) (neg2 b33)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  exact u5x5 h.g19.c2513 b50 b69 b54 b71 b56

theorem d11721 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 27 ∨ ¬ v 18 ∨ v 114 ∨ ¬ v 74 ∨ ¬ v 70 ∨ ¬ v 17 ∨ ¬ v 6 ∨ v 30 ∨ v 113 ∨ v 40 ∨ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b27) (neg2 b32)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b71 : v 71 := u9x0 (d11720 v h) (neg2 b32) b3 (neg2 b18) (neg2 b17) b40 b57 (neg2 b25) (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b255 : ¬ v 255 := u3x0 h.g33.c4114 (neg2 b71) b16
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b375 : ¬ v 375 := u2x0 h.g55.c7373 b256
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b15 : v 15 := u5x0 h.g44.c6130 b40 b153 (neg2 b220) b225
  have b179 : ¬ v 179 := u3x0 h.g27.c3628 (neg2 b84) b39
  have b215 : ¬ v 215 := u3x0 h.g30.c3860 (neg2 b84) b39
  have b13 : v 13 := u6x1 (d11585 v h) (neg2 b74) b215 b179 b251 b23
  exact u4x4 h.g1.c84 (neg2 b13) (neg2 b15) (neg2 b31) (neg2 b32)

theorem d11722 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 102 ∨ ¬ v 70 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u7x0 (d11705 v h) b35 (neg2 b33) b30 b40 b73 (neg2 b25)
  have b6 : v 6 := u7x0 (d11677 v h) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b27 : v 27 := u10x0 (d11719 v h) (neg2 b74) (neg2 b102) (neg2 b70) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b32 : ¬ v 32 := u14x0 (d11721 v h) (neg2 b27) (neg2 b18) b114 (neg2 b74) (neg2 b70) (neg2 b17) (neg2 b6) b30 b113 b40 b57 (neg2 b25) (neg2 b33)
  have b31 : v 31 := u5x3 h.g14.c1625 b26 b69 b30 b32
  have b71 : v 71 := u5x3 h.g14.c1619 b26 b69 b30 b32
  have b14 : ¬ v 14 := u4x1 h.g2.c241 (neg2 b6) (neg2 b27) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b13 : v 13 := u6x1 (d11585 v h) (neg2 b74) b215 b179 b251 b23
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b5 : ¬ v 5 := u4x0 h.g0.c73 (neg2 b13) (neg2 b27) (neg2 b31)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : ¬ v 189 := u3x1 h.g51.c7043 (neg2 b335) b3
  exact u5x5 h.g36.c4664 b5 b35 b153 b189 b225

theorem d11723 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 22 ∨ ¬ v 26 ∨ v 72 ∨ ¬ v 39 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u5x5 h.g17.c2219 b42 (neg2 b85) b46 b47 b72

theorem d11724 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 102 ∨ ¬ v 70 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : ¬ v 74 := u9x0 (d11722 v h) (neg2 b102) (neg2 b70) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1929 b35 b73 b74 b40
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b39 : v 39 := u5x3 h.g16.c1932 b35 b73 b74 b40
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b75 : v 75 := u5x3 h.g16.c1926 b35 b73 b74 b40
  have b17 : v 17 := u7x0 (d11705 v h) b35 (neg2 b33) b30 b40 b73 (neg2 b25)
  have b6 : v 6 := u7x0 (d11677 v h) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b26 : v 26 := u5x0 h.g14.c1623 b69 b30 b31 b72
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b85 : ¬ v 85 := u8x0 (d11723 v h) (neg2 b22) (neg2 b26) b72 (neg2 b39) (neg2 b17) (neg2 b25) (neg2 b33)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b42 : v 42 := u3x2 h.g22.c3107 (neg2 b102) (neg2 b86)
  have b27 : ¬ v 27 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b26)
  have b41 : ¬ v 41 := u4x2 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b42)
  have b32 : v 32 := u5x4 h.g14.c1688 b27 b73 b74 b31
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b16 : ¬ v 16 := u4x1 h.g2.c237 (neg2 b4) (neg2 b26) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49)
  have b230 : ¬ v 230 := u5x4 h.g35.c4514 b18 b34 (neg2 b158) (neg2 b194)
  exact u5x5 h.g44.c6232 b16 b40 b48 b56 b230

theorem d11725 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 84 ∨ v 230 ∨ v 155 ∨ v 34 ∨ v 156 ∨ v 157 ∨ v 375 ∨ v 182 ∨ v 183 ∨ v 16 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b194 : v 194 := u5x3 h.g44.c6208 b16 b40 b158 b230
  have b373 : ¬ v 373 := u2x0 h.g55.c7357 b184
  have b374 : ¬ v 374 := u3x0 h.g55.c7367 (neg2 b194) b34
  exact u4x4 h.g55.c7381 (neg2 b84) b373 b374 b375

theorem d11726 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 39 ∨ v 74 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b32 : v 32 := u5x4 h.g14.c1688 b27 b73 b74 b31
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  exact u5x5 h.g18.c2257 b43 b73 b74 b47 b48

theorem d11727 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 228 ∨ v 156 ∨ v 157 ∨ v 229 ∨ v 85 ∨ v 375 ∨ v 183 ∨ v 16 ∨ ¬ v 3 ∨ v 115 ∨ ¬ v 102 ∨ ¬ v 70 ∨ v 113 ∨ v 40 ∨ v 226 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : ¬ v 84 := u12x1 (d11725 v h) b85 b230 b155 b34 b156 b157 b375 b182 b183 b16 b40
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d11728 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 177 ∨ v 250 ∨ v 142 ∨ v 214 ∨ v 178 ∨ v 79 ∨ v 80 ∨ v 14 ∨ v 31 ∨ ¬ v 102 ∨ v 30 ∨ v 249 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inl z))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b141 : ¬ v 141 := u3x0 h.g25.c3379 (neg2 b77) b31
  have b213 : ¬ v 213 := u3x0 h.g30.c3843 (neg2 b77) b31
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  exact u5x5 h.g14.c1650 b26 (neg2 b77) b30 b31 b72

theorem d11729 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 70 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u7x0 (d11705 v h) b35 (neg2 b33) b30 b40 b73 (neg2 b25)
  have b6 : v 6 := u7x0 (d11677 v h) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u9x0 (d11722 v h) (neg2 b102) (neg2 b70) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : v 75 := u5x3 h.g16.c1926 b35 b73 b74 b40
  have b39 : v 39 := u5x3 h.g16.c1932 b35 b73 b74 b40
  have b83 : ¬ v 83 := u5x3 h.g16.c1929 b35 b73 b74 b40
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b3 : v 3 := u9x0 (d11724 v h) (neg2 b102) (neg2 b70) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b32 : v 32 := u5x4 h.g14.c1688 b27 b73 b74 b31
  have b80 : ¬ v 80 := u5x4 h.g14.c1687 b27 b73 b74 b31
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b375 : ¬ v 375 := u2x0 h.g55.c7373 b256
  have b41 : ¬ v 41 := u8x0 (d11726 v h) (neg2 b3) (neg2 b39) b74 (neg2 b6) b73 (neg2 b25) (neg2 b33)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b26 : v 26 := u13x0 (d11728 v h) b177 b250 b142 b214 b178 b79 b80 b14 b31 (neg2 b102) b30 b249
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  exact u18x18 (d11727 v h) (neg2 b26) b228 b156 b157 b229 b85 b375 b183 b16 (neg2 b3) b115 (neg2 b102) (neg2 b70) b113 b40 b226 (neg2 b25) (neg2 b33)

theorem d11730 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 22 ∨ v 12 ∨ v 80 ∨ v 78 ∨ ¬ v 69 ∨ ¬ v 17 ∨ v 40 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b37 : v 37 := u5x1 h.g17.c2061 b36 b78 b79 b40
  have b21 : v 21 := u5x1 h.g13.c1508 b20 b22 b79 b80
  exact u4x4 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33) (neg2 b37)

theorem d11731 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u7x0 (d11705 v h) b35 (neg2 b33) b30 b40 b73 (neg2 b25)
  have b6 : v 6 := u7x0 (d11677 v h) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b83 : ¬ v 83 := u11x0 (d11708 v h) (neg2 b3) b27 b78 (neg2 b74) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b32 : v 32 := u10x0 (d11709 v h) b247 b27 (neg2 b74) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b75 : ¬ v 75 := u16x0 (d11710 v h) b254 b24 (neg2 b32) (neg2 b84) b232 b196 b160 b198 b234 b162 b19 b35 b40 b93 (neg2 b25)
  have b38 : v 38 := u5x2 h.g16.c1944 b35 b73 b75 b40
  have b80 : ¬ v 80 := u5x4 h.g14.c1699 b27 b73 b30 b75
  have b41 : ¬ v 41 := u9x0 (d11684 v h) (neg2 b38) b75 (neg2 b32) (neg2 b3) (neg2 b6) b73 (neg2 b25) (neg2 b33)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b79 : v 79 := u9x0 (d11730 v h) b22 b12 b80 b78 (neg2 b69) (neg2 b17) b40 (neg2 b33)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b163 : v 163 := u17x1 (d11711 v h) b197 b80 b24 (neg2 b32) b125 b232 b196 b198 b234 b126 b27 b124 b78 b40 b231 (neg2 b25)
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d11732 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 30 ∨ ¬ v 33 ∨ v 40 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b102 : v 102 := u7x0 (d11731 v h) b35 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  exact u8x8 (d11729 v h) (neg2 b102) (neg2 b70) b35 b30 b40 b73 (neg2 b25) (neg2 b33)

theorem d11734 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 235 ∨ v 197 ∨ v 161 ∨ v 125 ∨ v 198 ∨ v 126 ∨ v 162 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d11735 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 163 ∨ v 235 ∨ ¬ v 17 ∨ v 39 ∨ v 27 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b24 : v 24 := u5x0 h.g44.c6289 b40 b163 b199 b235
  have b23 : v 23 := u5x0 h.g43.c5964 b39 b163 b199 b235
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  exact u5x5 h.g15.c1706 b27 b73 b30 b31 b32

theorem d11736 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 49 ∨ v 163 ∨ v 235 ∨ ¬ v 17 ∨ v 39 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  exact u5x5 h.g43.c5970 b23 b39 b163 b55 b235

theorem d11737 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 235 ∨ v 197 ∨ v 198 ∨ ¬ v 17 ∨ v 196 ∨ v 39 ∨ v 27 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b199 : v 199 := u10x0 (d11735 v h) b163 b235 (neg2 b17) b39 b27 b30 b40 b73 (neg2 b25)
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b31 : ¬ v 31 := u7x0 (d11736 v h) (neg2 b49) b163 b235 (neg2 b17) b39 (neg2 b25)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  exact u9x9 (d11706 v h) b163 b24 (neg2 b32) b235 b197 b196 b198 b40 (neg2 b25)

theorem d11738 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 75 ∨ v 71 ∨ v 232 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 39 ∨ v 6 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b35 : v 35 := u6x0 (d11732 v h) b30 (neg2 b33) b40 b73 (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b69 : ¬ v 69 := u12x0 (d11734 v h) b235 b197 b161 b125 b198 b126 b162 b160 b124 b196 b6
  have b163 : v 163 := u12x0 (d11737 v h) b235 b197 b198 (neg2 b17) b196 b39 b27 b30 b40 b73 (neg2 b25)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b5 : v 5 := u2x1 (d7947 v h) (neg2 b159)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b195 : ¬ v 195 := u3x0 h.g28.c3729 (neg2 b85) b43
  have b38 : v 38 := u5x2 h.g15.c1863 b34 b69 b71 b40
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d11739 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 4 ∨ v 26 ∨ ¬ v 34 ∨ v 17 ∨ v 6 ∨ ¬ v 70 ∨ v 27 ∨ ¬ v 35 ∨ v 30 ∨ v 57 ∨ ¬ v 76 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b212 : ¬ v 212 := u3x1 h.g46.c6517 (neg2 b271) b30
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b162 : v 162 := u6x2 (d8155 v h) (neg2 b70) b6 b43 (neg2 b163) b5
  have b18 : v 18 := u5x0 h.g35.c4492 (neg2 b122) b42 b199 b235
  have b19 : v 19 := u3x2 h.g26.c3518 (neg2 b162) (neg2 b76)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b34) (neg2 b35)

theorem d11740 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 235 ∨ ¬ v 158 ∨ v 50 ∨ v 163 ∨ v 155 ∨ ¬ v 34 ∨ ¬ v 75 ∨ ¬ v 35 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b127 : v 127 := u5x1 h.g35.c4453 b18 b163 b50 b235
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d11741 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 197 ∨ ¬ v 158 ∨ v 50 ∨ ¬ v 199 ∨ v 163 ∨ v 78 ∨ v 26 ∨ ¬ v 34 ∨ ¬ v 82 ∨ ¬ v 21 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 27 ∨ ¬ v 35 ∨ v 30 ∨ v 40 ∨ ¬ v 76 ∨ v 105 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b18 : v 18 := u10x0 (d11740 v h) b235 (neg2 b158) b50 b163 b155 (neg2 b34) (neg2 b75) (neg2 b35) (neg2 b76)
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b34) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b36 : v 36 := u5x0 h.g17.c2070 b37 (neg2 b82) b79 b40
  have b195 : v 195 := u7x4 (d11410 v h) b6 (neg2 b70) b198 b19 (neg2 b199) b105
  have b69 : ¬ v 69 := u12x0 (d11734 v h) b235 b197 b161 b125 b198 b126 b162 b160 b124 b196 b6
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b33) (neg2 b36)
  have b77 : ¬ v 77 := u3x1 h.g28.c3727 (neg2 b195) b27
  have b80 : ¬ v 80 := u5x4 h.g14.c1618 b26 b69 b30 b71
  exact u5x5 h.g11.c1192 b8 b77 b78 b79 b80

theorem d11742 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 102 ∨ ¬ v 70 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u6x0 (d11732 v h) b30 (neg2 b33) b40 b73 (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b39 : ¬ v 39 := u9x0 (d11620 v h) b6 b30 (neg2 b3) b27 (neg2 b70) b73 (neg2 b25) (neg2 b33)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b232 : ¬ v 232 := u3x0 h.g31.c3965 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b17 : ¬ v 17 := u14x0 (d11738 v h) (neg2 b75) b71 b232 b160 b124 b196 b39 b6 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b163 : ¬ v 163 := u13x0 (d11739 v h) b4 b26 (neg2 b34) b17 b6 (neg2 b70) b27 (neg2 b35) b30 b57 (neg2 b76) (neg2 b33)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b199 : v 199 := u4x2 (d7995 v h) b17 b163 b57
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b235 : v 235 := u20x0 (d11741 v h) b197 (neg2 b158) b50 (neg2 b199) b163 b78 b26 (neg2 b34) (neg2 b82) (neg2 b21) (neg2 b3) (neg2 b70) b27 (neg2 b35) b30 b40 (neg2 b76) b105 (neg2 b33)
  have b272 : ¬ v 272 := u3x0 h.g46.c6523 (neg2 b235) b27
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b140 : ¬ v 140 := u3x1 h.g45.c6501 (neg2 b269) b30
  exact u2x2 h.g48.c6794 (neg2 b305) b140

theorem d11743 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 75 ∨ v 114 ∨ v 113 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d11744 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 3 ∨ ¬ v 70 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b35 : v 35 := u6x0 (d11732 v h) b30 (neg2 b33) b40 b73 (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b232 : ¬ v 232 := u3x0 h.g31.c3965 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b39 : v 39 := u14x7 (d11738 v h) (neg2 b17) (neg2 b75) b71 b232 b160 b124 b196 b6 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  exact u9x9 (d11706 v h) b163 b24 (neg2 b32) b235 b197 b196 b198 b40 (neg2 b25)

theorem d11745 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ v 235 ∨ v 163 ∨ v 197 ∨ ¬ v 17 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : ¬ v 196 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b35 : v 35 := u6x0 (d11732 v h) b30 (neg2 b33) b40 b73 (neg2 b25)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b39 : v 39 := u12x6 (d11737 v h) b163 b235 b197 b198 (neg2 b17) b196 b27 b30 b40 b73 (neg2 b25)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  exact u9x9 (d11706 v h) b163 b24 (neg2 b32) b235 b197 b196 b198 b40 (neg2 b25)

theorem d11746 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 50 ∨ v 78 ∨ v 235 ∨ v 163 ∨ v 79 ∨ ¬ v 17 ∨ ¬ v 102 ∨ ¬ v 70 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b3 : ¬ v 3 := u8x0 (d11742 v h) (neg2 b102) (neg2 b70) b30 b40 b73 (neg2 b25) (neg2 b33)
  have b6 : v 6 := u8x0 (d11744 v h) b3 (neg2 b70) b30 b40 b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u6x0 (d11732 v h) b30 (neg2 b33) b40 b73 (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b80 : ¬ v 80 := u5x4 h.g15.c1705 b27 b73 b30 b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b56 : v 56 := u5x3 h.g44.c6295 b24 b40 b163 b235
  have b177 : ¬ v 177 := u3x0 h.g27.c3611 (neg2 b77) b31
  have b26 : ¬ v 26 := u4x0 h.g6.c573 (neg2 b32) (neg2 b50) (neg2 b56)
  exact u13x13 (d11728 v h) b26 b177 b250 b142 b214 b178 b79 b80 b14 b31 (neg2 b102) b30 b249

theorem d11747 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 50 ∨ ¬ v 196 ∨ v 235 ∨ v 163 ∨ ¬ v 107 ∨ ¬ v 17 ∨ v 114 ∨ v 3 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b35 : v 35 := u6x0 (d11732 v h) b30 (neg2 b33) b40 b73 (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b78 : ¬ v 78 := u3x1 h.g28.c3735 (neg2 b196) b27
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b74 : ¬ v 74 := u3x1 h.g28.c3734 (neg2 b196) b19
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b56 : v 56 := u5x3 h.g44.c6295 b24 b40 b163 b235
  have b49 : ¬ v 49 := u4x2 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b56)
  have b26 : ¬ v 26 := u4x0 h.g6.c573 (neg2 b32) (neg2 b50) (neg2 b56)
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b86 : ¬ v 86 := u3x1 h.g28.c3737 (neg2 b196) b43
  have b47 : v 47 := u5x3 h.g18.c2257 b43 b73 b74 b48
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b80 : ¬ v 80 := u5x4 h.g15.c1705 b27 b73 b30 b31
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b18 : v 18 := u3x2 h.g26.c3485 (neg2 b157) (neg2 b76)
  exact u9x9 (d11720 v h) b71 (neg2 b32) b3 (neg2 b18) (neg2 b17) b40 b57 (neg2 b25) (neg2 b33)

theorem d11748 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 163 ∨ ¬ v 107 ∨ v 197 ∨ ¬ v 17 ∨ ¬ v 102 ∨ ¬ v 70 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b35 : v 35 := u6x0 (d11732 v h) b30 (neg2 b33) b40 b73 (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b3 : ¬ v 3 := u8x0 (d11742 v h) (neg2 b102) (neg2 b70) b30 b40 b73 (neg2 b25) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b196 : v 196 := u10x0 (d11745 v h) b235 b163 b197 (neg2 b17) b30 b40 b73 (neg2 b25) (neg2 b33)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b74 : ¬ v 74 := u3x1 h.g28.c3734 (neg2 b196) b19
  have b78 : ¬ v 78 := u3x1 h.g28.c3735 (neg2 b196) b27
  have b50 : v 50 := u3x2 h.g22.c3108 (neg2 b102) (neg2 b90)
  have b39 : ¬ v 39 := u14x0 (d11746 v h) (neg2 b50) b78 b235 b163 b79 (neg2 b17) (neg2 b102) (neg2 b70) b30 b40 b73 (neg2 b25) (neg2 b33)
  have b32 : ¬ v 32 := u14x0 (d11747 v h) (neg2 b50) (neg2 b196) b235 b163 (neg2 b107) (neg2 b17) b114 b3 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b49 : ¬ v 49 := u7x1 (d11736 v h) (neg2 b31) b163 b235 (neg2 b17) b39 (neg2 b25)
  have b55 : v 55 := u5x3 h.g43.c5970 b23 b39 b163 b235
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b26 : ¬ v 26 := u4x0 h.g6.c572 (neg2 b31) (neg2 b50) (neg2 b55)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b71 : v 71 := u5x3 h.g14.c1619 b26 b69 b30 b32
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b86 : ¬ v 86 := u3x1 h.g28.c3737 (neg2 b196) b43
  have b88 : ¬ v 88 := u5x4 h.g18.c2256 b43 b73 b74 b47
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  exact u8x8 (d11437 v h) b77 (neg2 b84) b23 (neg2 b17) b78 b39 (neg2 b76) (neg2 b33)

theorem d11749 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 232 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b59 : v 59 := u3x2 h.g28.c3738 (neg2 b196) (neg2 b94)
  have b50 : v 50 := u3x2 h.g22.c3108 (neg2 b102) (neg2 b90)
  have b51 : v 51 := u3x2 h.g31.c3970 (neg2 b232) (neg2 b90)
  exact u4x4 h.g9.c764 (neg2 b50) (neg2 b51) (neg2 b58) (neg2 b59)

theorem d11750 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 50 ∨ v 196 ∨ ¬ v 58 ∨ v 78 ∨ ¬ v 94 ∨ ¬ v 235 ∨ v 266 ∨ v 79 ∨ v 197 ∨ v 125 ∨ v 198 ∨ v 126 ∨ v 3 ∨ v 27 ∨ ¬ v 35 ∨ v 40 ∨ v 57 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b49 : ¬ v 49 := u4x2 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b51)
  have b59 : ¬ v 59 := u4x3 h.g9.c764 (neg2 b50) (neg2 b51) (neg2 b58)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b124 : ¬ v 124 := u3x0 h.g23.c3274 (neg2 b94) b59
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b123 : v 123 := u5x1 h.g24.c3291 (neg2 b127) b124 b125 b126
  have b204 : v 204 := u5x3 h.g37.c4818 b27 (neg2 b127) b43 (neg2 b235)
  have b81 : v 81 := u2x1 h.g23.c3259 (neg2 b123)
  have b44 : v 44 := u5x0 (d10432 v h) (neg2 b127) b43 (neg2 b204) (neg2 b235)
  have b36 : v 36 := u5x0 h.g17.c2034 (neg2 b81) b78 b79 b40
  exact u4x4 h.g7.c619 (neg2 b33) (neg2 b36) (neg2 b41) (neg2 b44)

theorem d11751 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 51 ∨ v 196 ∨ ¬ v 235 ∨ v 266 ∨ v 197 ∨ v 198 ∨ v 3 ∨ v 27 ∨ ¬ v 35 ∨ v 57 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b127 : ¬ v 127 := u5x1 h.g38.c4824 b27 b43 b51 (neg2 b235)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d11752 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 196 ∨ ¬ v 58 ∨ ¬ v 235 ∨ v 266 ∨ v 79 ∨ ¬ v 75 ∨ ¬ v 17 ∨ v 3 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b35 : v 35 := u6x0 (d11732 v h) b30 (neg2 b33) b40 b73 (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b232 : v 232 := u5x2 h.g31.c3987 (neg2 b235) b231 b233 b234
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b51 : ¬ v 51 := u19x0 (d11750 v h) (neg2 b50) b196 (neg2 b58) b78 (neg2 b94) (neg2 b235) b266 b79 b197 b125 b198 b126 b3 b27 (neg2 b35) b40 b57 (neg2 b33)
  have b49 : v 49 := u12x0 (d11751 v h) b51 b196 (neg2 b235) b266 b197 b198 b3 b27 (neg2 b35) b57 (neg2 b33)
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b18 : ¬ v 18 := u4x1 h.g5.c449 (neg2 b17) (neg2 b49) (neg2 b50)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b39 : v 39 := u5x3 h.g15.c1869 b34 b69 b38 b40
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b56 : v 56 := u5x4 h.g19.c2582 b51 b73 b74 b55
  exact u4x4 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49) (neg2 b56)

theorem d11753 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 187 ∨ ¬ v 49 ∨ v 51 ∨ v 196 ∨ ¬ v 58 ∨ v 78 ∨ v 74 ∨ v 163 ∨ v 79 ∨ v 197 ∨ ¬ v 17 ∨ v 114 ∨ v 186 ∨ v 3 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b35 : v 35 := u6x0 (d11732 v h) b30 (neg2 b33) b40 b73 (neg2 b25)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49)
  have b55 : v 55 := u5x3 h.g19.c2582 b51 b73 b74 b56
  have b64 : v 64 := u5x4 h.g44.c6297 b24 b40 b163 b56
  have b31 : ¬ v 31 := u4x1 h.g6.c566 (neg2 b25) (neg2 b49) (neg2 b55)
  have b39 : ¬ v 39 := u4x1 h.g7.c650 (neg2 b33) (neg2 b49) (neg2 b55)
  have b23 : ¬ v 23 := u4x1 h.g5.c454 (neg2 b17) (neg2 b49) (neg2 b55)
  have b26 : ¬ v 26 := u4x0 h.g7.c601 (neg2 b32) (neg2 b58) (neg2 b64)
  have b80 : ¬ v 80 := u5x4 h.g15.c1705 b27 b73 b30 b31
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b225 : ¬ v 225 := u7x3 (d11038 v h) (neg2 b115) b26 b57 b30 b221 b3
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b63 : v 63 := u5x4 h.g43.c5966 b23 b39 b163 b199
  exact u4x4 h.g2.c196 (neg2 b13) (neg2 b15) (neg2 b63) (neg2 b64)

theorem d11754 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 296 ∨ v 90 ∨ v 196 ∨ ¬ v 58 ∨ v 78 ∨ v 74 ∨ ¬ v 235 ∨ v 163 ∨ ¬ v 107 ∨ v 197 ∨ ¬ v 17 ∨ v 114 ∨ v 186 ∨ v 3 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b35 : v 35 := u6x0 (d11732 v h) b30 (neg2 b33) b40 b73 (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b49 : v 49 := u12x0 (d11751 v h) b51 b196 (neg2 b235) b266 b197 b198 b3 b27 (neg2 b35) b57 (neg2 b33)
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b32 : ¬ v 32 := u20x0 (d11753 v h) b187 (neg2 b49) b51 b196 (neg2 b58) b78 b74 b163 b79 b197 (neg2 b17) b114 b186 b3 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b92 : ¬ v 92 := u5x4 h.g19.c2581 b51 b73 b74 b55
  have b63 : v 63 := u5x4 h.g43.c5972 b23 b39 b163 b55
  have b89 : v 89 := u4x0 h.g19.c2411 b90 b91 b92
  have b26 : ¬ v 26 := u4x0 h.g7.c600 (neg2 b31) (neg2 b58) (neg2 b63)
  have b295 : v 295 := u4x1 h.g48.c6735 (neg2 b89) b296 b297
  have b71 : v 71 := u5x3 h.g14.c1619 b26 b69 b30 b32
  have b127 : ¬ v 127 := u3x1 h.g47.c6714 (neg2 b295) b51
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b77 : v 77 := u8x0 (d11437 v h) (neg2 b84) b23 (neg2 b17) b78 b39 (neg2 b76) (neg2 b33)
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  exact u3x3 h.g28.c3727 (neg2 b195) (neg2 b77) b27

theorem d11755 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 107 ∨ ¬ v 75 ∨ ¬ v 17 ∨ ¬ v 102 ∨ ¬ v 70 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b35 : v 35 := u6x0 (d11732 v h) b30 (neg2 b33) b40 b73 (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b3 : ¬ v 3 := u8x0 (d11742 v h) (neg2 b102) (neg2 b70) b30 b40 b73 (neg2 b25) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b235 : v 235 := u12x0 (d11748 v h) b163 (neg2 b107) b197 (neg2 b17) (neg2 b102) (neg2 b70) b30 b40 b73 (neg2 b25) (neg2 b33)
  have b232 : v 232 := u5x2 h.g31.c3987 (neg2 b235) b231 b233 b234
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b50 : ¬ v 50 := u14x0 (d11752 v h) b196 (neg2 b58) (neg2 b235) b266 b79 (neg2 b75) (neg2 b17) b3 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b51 : v 51 := u20x0 (d11754 v h) b296 b90 b196 (neg2 b58) b78 b74 (neg2 b235) b163 (neg2 b107) b197 (neg2 b17) b114 b186 b3 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b49 : ¬ v 49 := u4x2 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b51)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b204 : v 204 := u5x3 h.g37.c4818 b27 (neg2 b127) b43 (neg2 b235)
  have b44 : v 44 := u5x0 (d10432 v h) (neg2 b127) b43 (neg2 b204) (neg2 b235)
  have b36 : ¬ v 36 := u4x1 h.g7.c619 (neg2 b33) (neg2 b41) (neg2 b44)
  have b20 : ¬ v 20 := u4x1 h.g5.c423 (neg2 b17) (neg2 b41) (neg2 b44)
  have b37 : v 37 := u5x1 h.g17.c2061 b36 b78 b79 b40
  have b21 : v 21 := u5x1 h.g13.c1494 b20 b78 (neg2 b75) (neg2 b76)
  exact u4x4 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33) (neg2 b37)

theorem d11756 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 27 ∨ v 30 ∨ ¬ v 163 ∨ ¬ v 17 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 51 ∨ ¬ v 232 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b35 : v 35 := u6x0 (d11732 v h) b30 (neg2 b33) b40 b73 (neg2 b25)
  have b3 : ¬ v 3 := u8x0 (d11742 v h) (neg2 b102) (neg2 b70) b30 b40 b73 (neg2 b25) (neg2 b33)
  have b49 : ¬ v 49 := u4x2 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b51)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b86 : ¬ v 86 := u3x1 h.g31.c3969 (neg2 b232) b43
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  have b77 : ¬ v 77 := u3x1 h.g26.c3495 (neg2 b159) b27
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b36 : v 36 := u5x0 h.g16.c2007 b77 b78 b79 b40
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d11757 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 31 ∨ ¬ v 40 ∨ ¬ v 17 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 51 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b3 : ¬ v 3 := u4x0 h.g3.c254 (neg2 b6) (neg2 b33) (neg2 b35)
  have b49 : ¬ v 49 := u4x2 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b51)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b48 : ¬ v 48 := u4x3 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  exact u5x5 h.g18.c2257 b43 b73 b74 b47 b48

theorem d11758 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 35 ∨ v 39 ∨ ¬ v 40 ∨ v 27 ∨ ¬ v 17 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u5x2 h.g16.c1931 b35 b73 b39 (neg2 b84)
  have b38 : v 38 := u5x2 h.g16.c1949 b35 b73 b39 (neg2 b84)
  exact u8x8 (d11434 v h) (neg2 b40) (neg2 b38) (neg2 b17) (neg2 b74) b27 b73 (neg2 b25) (neg2 b33)

theorem d11761 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 211 ∨ ¬ v 30 ∨ ¬ v 17 ∨ v 326 ∨ v 105 ∨ ¬ v 25 ∨ ¬ v 51 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b49 : ¬ v 49 := u4x2 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b51)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  exact u4x4 h.g30.c3838 (neg2 b212) b209 b210 b211

theorem d11762 (v : Nat → Prop) (h : Inputs v) : v 212 ∨ v 308 ∨ v 3 ∨ ¬ v 163 ∨ v 326 ∨ ¬ v 58 ∨ ¬ v 6 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : ¬ v 212 := fun z => rejected (Or.inl z)
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b59 : v 59 := u3x2 h.g50.c6979 (neg2 b327) (neg2 b163)
  exact u4x4 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58) (neg2 b59)

theorem d11765 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 232 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  exact u4x4 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b58) (neg2 b59)

theorem d11767 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 19 ∨ v 30 ∨ ¬ v 17 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 232 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b40 : v 40 := u8x4 (d11742 v h) (neg2 b3) (neg2 b102) (neg2 b70) b30 b73 (neg2 b25) (neg2 b33)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b113 : ¬ v 113 := u5x0 (d11454 v h) b197 b196 b198 b35
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u9x9 (d11758 v h) (neg2 b84) b35 b39 (neg2 b40) b27 (neg2 b17) b73 (neg2 b25) (neg2 b33)

theorem d11768 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 30 ∨ v 3 ∨ v 197 ∨ v 74 ∨ v 198 ∨ ¬ v 107 ∨ v 114 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 51 ∨ v 196 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b40 : v 40 := u6x3 (d11732 v h) b35 b30 (neg2 b33) b73 (neg2 b25)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b113 : ¬ v 113 := u5x0 (d11454 v h) b197 b196 b198 b35
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b27 : v 27 := u5x0 h.g15.c1706 b73 b30 b31 b32
  have b49 : ¬ v 49 := u4x2 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b51)
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41)
  exact u5x5 h.g18.c2257 b43 b73 b74 b47 b48

theorem d11770 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 27 ∨ v 30 ∨ ¬ v 17 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 51 ∨ ¬ v 232 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b163 : ¬ v 163 := u11x3 (d11756 v h) b40 b27 b30 (neg2 b17) b73 (neg2 b25) (neg2 b33) (neg2 b51) (neg2 b232) (neg2 b102)
  exact u11x11 (d11755 v h) b163 (neg2 b107) (neg2 b75) (neg2 b17) (neg2 b102) (neg2 b70) b30 b40 b73 (neg2 b25) (neg2 b33)

theorem d11771 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 3 ∨ v 19 ∨ ¬ v 17 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 51 ∨ ¬ v 232 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b35 : v 35 := u13x0 (d11768 v h) b30 b3 b197 b74 b198 (neg2 b107) b114 b73 (neg2 b25) (neg2 b33) (neg2 b51) b196
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b40 : v 40 := u10x0 (d11770 v h) b27 b30 (neg2 b17) b73 (neg2 b25) (neg2 b33) (neg2 b51) (neg2 b232) (neg2 b102)
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b31 : ¬ v 31 := u10x1 (d11757 v h) (neg2 b35) (neg2 b40) (neg2 b17) b73 (neg2 b25) (neg2 b33) (neg2 b51) (neg2 b6) (neg2 b232)
  exact u5x5 h.g15.c1706 b27 b73 b30 b31 b32

theorem d11773 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 102 ∨ v 32 ∨ ¬ v 35 ∨ ¬ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b3 : ¬ v 3 := u4x0 h.g3.c254 (neg2 b6) (neg2 b33) (neg2 b35)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b18 : v 18 := u5x0 h.g12.c1377 b69 b22 (neg2 b75) (neg2 b76)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b31 : v 31 := u5x3 h.g14.c1688 b27 b73 b74 b32
  have b39 : v 39 := u5x3 h.g15.c1869 b34 b69 b38 b40
  exact u4x4 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d11774 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 102 ∨ v 32 ∨ ¬ v 35 ∨ ¬ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b3 : ¬ v 3 := u4x0 h.g3.c254 (neg2 b6) (neg2 b33) (neg2 b35)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b40 : v 40 := u9x0 (d11773 v h) (neg2 b102) b32 (neg2 b35) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b362 : ¬ v 362 := u2x0 h.g54.c7266 b184
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b18 : v 18 := u5x0 h.g12.c1377 b69 b22 (neg2 b75) (neg2 b76)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b31 : v 31 := u5x3 h.g14.c1688 b27 b73 b74 b32
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b364 : ¬ v 364 := u2x0 h.g54.c7282 b256
  have b84 : ¬ v 84 := u5x4 h.g15.c1868 b34 b69 b38 b39
  have b72 : v 72 := u5x4 h.g15.c1867 b34 b69 b38 b39
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b363 : v 363 := u5x3 h.g54.c7290 (neg2 b72) b361 b362 b364
  have b49 : ¬ v 49 := u10x1 (d11321 v h) (neg2 b18) b224 b116 b3 (neg2 b17) b39 b38 (neg2 b25) (neg2 b33)
  have b220 : v 220 := u2x1 h.g54.c7274 (neg2 b363)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b217 : v 217 := u4x1 h.g30.c3888 (neg2 b220) b218 b219
  exact u2x2 h.g30.c3864 (neg2 b217) b89

theorem d11775 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 32 ∨ ¬ v 35 ∨ ¬ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b3 : ¬ v 3 := u4x0 h.g3.c254 (neg2 b6) (neg2 b33) (neg2 b35)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b40 : v 40 := u9x0 (d11773 v h) (neg2 b102) b32 (neg2 b35) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b17 : ¬ v 17 := u9x0 (d11774 v h) (neg2 b102) b32 (neg2 b35) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b113 : v 113 := u5x3 (d11743 v h) b17 (neg2 b75) b114 (neg2 b76)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b71 : v 71 := u4x0 (d7864 v h) b2 b15 b11
  exact u8x8 (d11615 v h) (neg2 b71) b184 b254 b218 b148 b217 b16 b253

theorem d11776 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ ¬ v 35 ∨ ¬ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b17 : ¬ v 17 := u4x0 h.g4.c394 (neg2 b19) (neg2 b33) (neg2 b35)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b75 : ¬ v 75 := u5x1 (d11743 v h) b17 b114 b113 (neg2 b76)
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b16 : v 16 := u5x4 h.g10.c1131 b6 b73 b12 b75
  have b72 : ¬ v 72 := u5x4 h.g11.c1157 b6 (neg2 b69) b12 b75
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b40 : ¬ v 40 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b33)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b34 : v 34 := u5x0 h.g16.c1902 b37 b70 (neg2 b83) b40
  have b36 : v 36 := u5x0 h.g17.c2064 b37 b78 (neg2 b83) b40
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b58 : ¬ v 58 := u4x2 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b59)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b20 : ¬ v 20 := u4x2 (d9352 v h) (neg2 b19) (neg2 b36) b5
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b63 : v 63 := u5x3 h.g20.c2887 b58 b61 (neg2 b94) b72
  have b23 : v 23 := u5x3 h.g13.c1452 b20 b77 (neg2 b74) (neg2 b76)
  exact u4x4 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59) (neg2 b63)

theorem d11777 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b102 : v 102 := u7x0 (d11776 v h) (neg2 b35) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b32 : v 32 := u8x1 (d11775 v h) (neg2 b102) (neg2 b35) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b3 : ¬ v 3 := u4x0 h.g3.c254 (neg2 b6) (neg2 b33) (neg2 b35)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b18 : v 18 := u5x0 h.g12.c1377 b69 b22 (neg2 b75) (neg2 b76)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b11 : v 11 := u7x0 (d11504 v h) b210 b174 b246 b175 b211 b247
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b71 : v 71 := u9x0 (d11720 v h) (neg2 b32) b3 (neg2 b18) (neg2 b17) b40 b57 (neg2 b25) (neg2 b33)
  have b15 : ¬ v 15 := u4x1 h.g1.c83 (neg2 b11) (neg2 b30) (neg2 b32)
  have b39 : v 39 := u5x3 h.g15.c1869 b34 b69 b38 b40
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b66 : ¬ v 66 := u6x5 (d8288 v h) b15 b255 b219 b183 b253
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b80 : ¬ v 80 := u5x4 h.g14.c1687 b27 b73 b74 b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  exact u4x4 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36) (neg2 b39)

theorem d11778 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 70 ∨ v 15 ∨ v 22 ∨ ¬ v 116 ∨ ¬ v 17 ∨ v 185 ∨ ¬ v 75 ∨ ¬ v 32 ∨ v 186 ∨ v 57 ∨ ¬ v 76 ∨ ¬ v 33 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b18 : v 18 := u5x0 h.g12.c1377 b69 b22 (neg2 b75) (neg2 b76)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b71 : v 71 := u9x0 (d11720 v h) (neg2 b32) b3 (neg2 b18) (neg2 b17) b40 b57 (neg2 b25) (neg2 b33)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b56 : v 56 := u5x3 h.g44.c6133 b15 b40 b153 b225
  have b189 : v 189 := u5x3 h.g44.c6127 b15 b40 b153 b225
  have b49 : ¬ v 49 := u4x2 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b56)
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  exact u2x2 h.g28.c3681 (neg2 b188) b92

theorem d11779 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 35 ∨ v 114 ∨ v 186 ∨ ¬ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1947 b35 b73 b38 b40
  have b75 : v 75 := u5x3 h.g16.c1944 b35 b73 b38 b40
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b11 : v 11 := u6x0 (d11494 v h) b210 b174 b246 (neg2 b84) b38
  have b15 : ¬ v 15 := u4x1 h.g1.c83 (neg2 b11) (neg2 b30) (neg2 b32)
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b74 : ¬ v 74 := u4x1 (d10805 v h) b24 (neg2 b75) b15
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b3 : v 3 := u14x0 (d11778 v h) (neg2 b70) b15 b22 (neg2 b116) (neg2 b17) b185 (neg2 b75) (neg2 b32) b186 b57 (neg2 b76) (neg2 b33) (neg2 b25)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d11780 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 17 ∨ v 31 ∨ v 32 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b74 : v 74 := u5x2 h.g14.c1688 b27 b73 b31 b32
  exact u3x3 h.g31.c3966 (neg2 b232) (neg2 b74) b19

theorem d11781 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 157 ∨ ¬ v 71 ∨ ¬ v 158 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 70 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11782 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 40 ∨ ¬ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b35 : ¬ v 35 := u6x0 (d11777 v h) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1947 b35 b73 b38 b40
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b75 : v 75 := u5x3 h.g16.c1944 b35 b73 b38 b40
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b11 : v 11 := u6x0 (d11494 v h) b210 b174 b246 (neg2 b84) b38
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b39 : v 39 := u5x3 h.g16.c1950 b35 b73 b38 b40
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b186 : ¬ v 186 := u3x0 h.g28.c3672 (neg2 b94) b57
  have b32 : ¬ v 32 := u8x0 (d11779 v h) b35 b114 b186 (neg2 b33) (neg2 b30) b73 (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b3 : ¬ v 3 := u8x0 (d11780 v h) (neg2 b6) (neg2 b17) b31 b32 b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b18 : v 18 := u5x0 h.g12.c1377 b69 b22 (neg2 b75) (neg2 b76)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b71 : v 71 := u5x3 h.g15.c1863 b34 b69 b38 b40
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b19 : ¬ v 19 := u8x0 (d11781 v h) b157 (neg2 b71) (neg2 b158) (neg2 b18) (neg2 b6) (neg2 b70) b35
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b27 : v 27 := u5x0 h.g14.c1688 b73 b74 b31 b32
  have b51 : ¬ v 51 := u10x7 (d11761 v h) (neg2 b27) b211 (neg2 b30) (neg2 b17) b326 b105 (neg2 b25) (neg2 b6) (neg2 b232)
  have b5 : ¬ v 5 := u4x0 h.g0.c72 (neg2 b11) (neg2 b27) (neg2 b30)
  exact u5x5 h.g36.c4670 b5 b35 b153 b51 b225

theorem d11783 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : ¬ v 35 := u6x0 (d11777 v h) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1950 b35 b73 b38 b40
  have b75 : v 75 := u5x3 h.g16.c1944 b35 b73 b38 b40
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b70 : ¬ v 70 := u7x0 (d11782 v h) b40 (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b14 : v 14 := u9x6 (d11673 v h) b102 b215 b179 b251 b143 b23 b249 b105
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : ¬ v 3 := u4x0 h.g3.c258 (neg2 b14) (neg2 b33) (neg2 b39)
  exact u2x2 (d7925 v h) (neg2 b69) b3

theorem d11784 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 75 ∨ v 245 ∨ v 114 ∨ ¬ v 76 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b137 : ¬ v 137 := u3x0 h.g24.c3352 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b173 : ¬ v 173 := u3x0 h.g27.c3584 (neg2 b69) b12
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d11785 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 173 ∨ v 209 ∨ v 137 ∨ v 138 ∨ ¬ v 75 ∨ v 245 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d11786 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 138 ∨ ¬ v 107 ∨ ¬ v 75 ∨ ¬ v 40 ∨ v 245 ∨ v 114 ∨ ¬ v 76 ∨ ¬ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : ¬ v 101 := u7x0 (d11784 v h) (neg2 b75) b245 b114 (neg2 b76) (neg2 b30) (neg2 b25)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b137 : ¬ v 137 := u3x0 h.g24.c3352 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b173 : ¬ v 173 := u3x0 h.g27.c3584 (neg2 b69) b12
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b8 : v 8 := u5x0 h.g11.c1221 (neg2 b69) b78 b79 b16
  have b22 : v 22 := u8x0 (d11785 v h) b173 b209 b137 b138 (neg2 b75) b245 (neg2 b76)
  have b17 : ¬ v 17 := u4x0 h.g4.c369 (neg2 b22) (neg2 b25) (neg2 b30)
  have b113 : v 113 := u5x3 (d11743 v h) b17 (neg2 b75) b114 (neg2 b76)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  exact u4x4 (d7900 v h) b79 b78 b15 b7

theorem d11787 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 262 ∨ ¬ v 21 ∨ v 67 ∨ ¬ v 71 ∨ v 154 ∨ v 11 ∨ ¬ v 199 ∨ v 209 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 70 ∨ v 57 ∨ ¬ v 76 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b59 : v 59 := u3x2 h.g50.c6987 (neg2 b328) (neg2 b199)
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b68 : ¬ v 68 := u3x1 h.g30.c3831 (neg2 b211) b11
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b18 : ¬ v 18 := u4x0 h.g5.c486 (neg2 b21) (neg2 b58) (neg2 b61)
  exact u3x3 h.g26.c3485 (neg2 b157) (neg2 b76) b18

theorem d11788 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 75 ∨ ¬ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u6x0 (d11777 v h) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b101 : ¬ v 101 := u7x0 (d11784 v h) (neg2 b75) b245 b114 (neg2 b76) (neg2 b30) (neg2 b25)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b40 : v 40 := u6x0 (d11783 v h) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b186 : ¬ v 186 := u3x0 h.g28.c3672 (neg2 b94) b57
  have b32 : ¬ v 32 := u8x0 (d11779 v h) b35 b114 b186 (neg2 b33) (neg2 b30) b73 (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b113 : v 113 := u5x3 (d11743 v h) b17 (neg2 b75) b114 (neg2 b76)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b209 : ¬ v 209 := u3x0 h.g29.c3819 (neg2 b81) b38
  have b173 : ¬ v 173 := u3x0 h.g27.c3587 (neg2 b81) b38
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b137 : ¬ v 137 := u2x0 (d7942 v h) b11
  have b71 : v 71 := u4x0 (d7864 v h) b2 b15 b11
  have b13 : v 13 := u4x1 (d7870 v h) b11 b15 b2
  have b67 : ¬ v 67 := u4x0 (d7867 v h) b2 b11 b15
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b22 : v 22 := u8x0 (d11785 v h) b173 b209 b137 b138 (neg2 b75) b245 (neg2 b76)
  have b31 : ¬ v 31 := u4x3 h.g0.c62 (neg2 b1) (neg2 b13) (neg2 b25)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b12 : v 12 := u15x0 (d11787 v h) (neg2 b262) (neg2 b21) b67 (neg2 b71) b154 b11 (neg2 b199) b209 (neg2 b6) (neg2 b58) (neg2 b70) b57 (neg2 b76) (neg2 b94)
  have b27 : ¬ v 27 := u4x2 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b30)
  have b19 : ¬ v 19 := u4x2 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b22)
  have b74 : v 74 := u5x2 h.g14.c1688 b27 b73 b31 b32
  exact u3x3 h.g31.c3966 (neg2 b232) (neg2 b74) b19

theorem d11789 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : v 40 := u6x0 (d11783 v h) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b186 : ¬ v 186 := u3x0 h.g28.c3672 (neg2 b94) b57
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b35 : ¬ v 35 := u6x0 (d11777 v h) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b32 : ¬ v 32 := u8x0 (d11779 v h) b35 b114 b186 (neg2 b33) (neg2 b30) b73 (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b101 : ¬ v 101 := u7x0 (d11784 v h) (neg2 b75) b245 b114 (neg2 b76) (neg2 b30) (neg2 b25)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b69 : ¬ v 69 := u12x0 (d11786 v h) b138 (neg2 b107) (neg2 b75) (neg2 b40) b245 b114 (neg2 b76) (neg2 b33) (neg2 b30) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u7x0 (d11788 v h) (neg2 b75) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b18 : v 18 := u5x0 h.g12.c1377 b69 b22 (neg2 b75) (neg2 b76)
  have b11 : v 11 := u7x0 (d11504 v h) b210 b174 b246 b175 b211 b247
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b1 : ¬ v 1 := u4x0 h.g0.c61 (neg2 b11) (neg2 b25) (neg2 b30)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b39 : v 39 := u5x3 h.g16.c1949 b35 b73 b38 (neg2 b84)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b71 : v 71 := u5x3 h.g15.c1862 b34 b69 b38 (neg2 b84)
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b3 : ¬ v 3 := u8x0 (d11780 v h) (neg2 b6) (neg2 b17) b31 b32 b73 (neg2 b25) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b19 : ¬ v 19 := u8x0 (d11781 v h) b157 (neg2 b71) (neg2 b158) (neg2 b18) (neg2 b6) (neg2 b70) b35
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b27 : v 27 := u5x0 h.g14.c1688 b73 b74 b31 b32
  have b51 : ¬ v 51 := u10x7 (d11761 v h) (neg2 b27) b211 (neg2 b30) (neg2 b17) b326 b105 (neg2 b25) (neg2 b6) (neg2 b232)
  have b5 : ¬ v 5 := u4x0 h.g0.c72 (neg2 b11) (neg2 b27) (neg2 b30)
  exact u5x5 h.g36.c4670 b5 b35 b153 b51 b225

theorem d11790 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 148 ∨ v 182 ∨ v 254 ∨ v 218 ∨ v 217 ∨ v 181 ∨ v 16 ∨ v 253 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b181 : ¬ v 181 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b183 : ¬ v 183 := u3x0 h.g27.c3650 (neg2 b71) b16
  have b184 : v 184 := u8x1 (d11615 v h) (neg2 b71) b254 b218 b148 b217 b16 b253
  exact u4x4 h.g28.c3656 (neg2 b184) b181 b182 b183

theorem d11791 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b35 : ¬ v 35 := u6x0 (d11777 v h) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b40 : v 40 := u6x0 (d11783 v h) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b75 : ¬ v 75 := u6x0 (d11789 v h) (neg2 b33) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b84 : ¬ v 84 := u5x4 h.g16.c1943 b35 b73 b38 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b102 : ¬ v 102 := u3x2 (d11765 v h) (neg2 b106) (neg2 b232)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b173 : ¬ v 173 := u3x0 h.g27.c3584 (neg2 b69) b12
  have b6 : v 6 := u5x0 h.g11.c1158 (neg2 b69) b12 b75 b16
  have b181 : ¬ v 181 := u3x0 h.g27.c3634 (neg2 b69) b16
  have b217 : ¬ v 217 := u3x0 h.g30.c3866 (neg2 b69) b16
  have b210 : ¬ v 210 := u3x0 h.g29.c3827 (neg2 b83) b38
  have b246 : ¬ v 246 := u3x0 h.g32.c4059 (neg2 b83) b38
  have b174 : ¬ v 174 := u3x0 h.g27.c3595 (neg2 b83) b38
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b64 : v 64 := u5x4 h.g20.c2802 b57 b61 (neg2 b94) b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2801 b57 b61 (neg2 b94) b67
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b71 : ¬ v 71 := u9x0 (d11790 v h) b148 b182 b254 b218 b217 b181 b16 b253
  have b72 : v 72 := u5x4 h.g20.c2881 b58 b61 (neg2 b94) b71
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  exact u5x5 h.g49.c6859 (neg2 b74) b309 b310 b311 b312

theorem d11792 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 211 ∨ v 175 ∨ v 312 ∨ ¬ v 83 ∨ v 309 ∨ v 173 ∨ v 209 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b210 : ¬ v 210 := u3x0 h.g29.c3827 (neg2 b83) b38
  have b174 : ¬ v 174 := u3x0 h.g27.c3595 (neg2 b83) b38
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  exact u5x5 h.g49.c6859 (neg2 b74) b309 b310 b311 b312

theorem d11793 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 22 ∨ v 265 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b262 : ¬ v 262 := u3x0 h.g45.c6443 (neg2 b176) b12
  have b266 : ¬ v 266 := u3x0 h.g45.c6476 (neg2 b176) b22
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d11794 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 2 ∨ v 57 ∨ ¬ v 59 ∨ v 17 ∨ v 24 ∨ v 15 ∨ v 173 ∨ v 209 ∨ v 245 ∨ v 12 ∨ ¬ v 19 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b64 : v 64 := u5x4 h.g20.c2802 b57 b61 (neg2 b94) b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2801 b57 b61 (neg2 b94) b67
  have b35 : ¬ v 35 := u4x0 h.g8.c690 (neg2 b40) (neg2 b59) (neg2 b64)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b72 : v 72 := u5x4 h.g20.c2881 b58 b61 (neg2 b94) b71
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b38 : v 38 := u9x0 (d11792 v h) b211 b175 b312 (neg2 b83) b309 b173 b209 (neg2 b74)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b220 : ¬ v 220 := u3x1 h.g49.c6850 (neg2 b311) b24
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b184 : v 184 := u4x1 h.g44.c6072 b148 b220 b256
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  exact u3x3 h.g45.c6478 (neg2 b266) (neg2 b184) b24

theorem d11795 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 362 ∨ ¬ v 266 ∨ ¬ v 21 ∨ v 363 ∨ ¬ v 328 ∨ ¬ v 2 ∨ ¬ v 59 ∨ ¬ v 6 ∨ v 254 ∨ v 15 ∨ ¬ v 19 ∨ v 71 ∨ v 118 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : v 328 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b361 : ¬ v 361 := u2x0 h.g53.c7258 b148
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b72 : v 72 := u5x4 h.g20.c2881 b58 b61 (neg2 b94) b71
  have b194 : ¬ v 194 := u3x1 h.g50.c6986 (neg2 b328) b58
  have b122 : v 122 := u5x1 h.g40.c5181 b10 b158 b194 b61
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b364 : v 364 := u5x4 h.g54.c7290 (neg2 b72) b361 b362 b363
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b256 : v 256 := u2x1 h.g54.c7282 (neg2 b364)
  have b95 : ¬ v 95 := u3x1 h.g23.c3249 (neg2 b120) b58
  have b255 : v 255 := u4x3 h.g33.c4120 (neg2 b256) b253 b254
  exact u2x2 h.g33.c4112 (neg2 b255) b95

theorem d11796 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 21 ∨ v 363 ∨ ¬ v 328 ∨ ¬ v 38 ∨ ¬ v 2 ∨ v 57 ∨ ¬ v 59 ∨ ¬ v 6 ∨ v 254 ∨ v 24 ∨ v 15 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 71 ∨ v 118 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : v 328 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b362 : ¬ v 362 := u2x0 h.g54.c7266 b184
  have b35 : v 35 := u15x0 (d11795 v h) b362 (neg2 b266) (neg2 b21) b363 (neg2 b328) (neg2 b2) (neg2 b59) (neg2 b6) b254 b15 (neg2 b19) b71 b118 (neg2 b232)
  have b64 : ¬ v 64 := u4x3 h.g8.c690 (neg2 b35) (neg2 b40) (neg2 b59)
  have b62 : ¬ v 62 := u4x3 h.g8.c688 (neg2 b35) (neg2 b38) (neg2 b59)
  have b67 : v 67 := u5x3 h.g20.c2811 b57 b61 b62 b64
  have b220 : ¬ v 220 := u3x1 h.g50.c6991 (neg2 b328) b64
  have b255 : ¬ v 255 := u3x0 h.g33.c4113 (neg2 b67) b15
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  exact u4x4 h.g33.c4120 (neg2 b256) b253 b254 b255

theorem d11797 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 363 ∨ ¬ v 328 ∨ ¬ v 38 ∨ ¬ v 2 ∨ v 57 ∨ v 265 ∨ ¬ v 59 ∨ ¬ v 6 ∨ v 254 ∨ v 24 ∨ v 16 ∨ v 15 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 71 ∨ v 118 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : v 328 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b208 : ¬ v 208 := u3x1 h.g50.c6989 (neg2 b328) b61
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b266 : ¬ v 266 := u17x0 (d11796 v h) (neg2 b21) b363 (neg2 b328) (neg2 b38) (neg2 b2) b57 (neg2 b59) (neg2 b6) b254 b24 b15 (neg2 b19) (neg2 b40) b71 b118 (neg2 b232)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b276 : ¬ v 276 := u3x0 h.g46.c6560 (neg2 b256) b15
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d11798 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 182 ∨ v 254 ∨ v 218 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b255 : ¬ v 255 := u3x0 h.g33.c4113 (neg2 b67) b15
  have b183 : ¬ v 183 := u3x0 h.g27.c3649 (neg2 b67) b15
  have b219 : ¬ v 219 := u3x0 h.g30.c3881 (neg2 b67) b15
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d11799 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 312 ∨ ¬ v 37 ∨ ¬ v 21 ∨ ¬ v 2 ∨ v 57 ∨ v 309 ∨ v 265 ∨ ¬ v 59 ∨ ¬ v 6 ∨ v 24 ∨ v 16 ∨ v 15 ∨ v 12 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ v 118 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b363 : v 363 := u18x1 (d11797 v h) (neg2 b21) (neg2 b328) (neg2 b38) (neg2 b2) b57 b265 (neg2 b59) (neg2 b6) b254 b24 b16 b15 (neg2 b19) (neg2 b40) b71 b118 (neg2 b232)
  exact u3x3 h.g54.c7280 (neg2 b363) (neg2 b212) b12

theorem d11800 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 16 ∨ v 15 ∨ v 12 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ v 33 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b173 : ¬ v 173 := u3x0 h.g27.c3584 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b75 : ¬ v 75 := u4x2 (d10805 v h) b24 (neg2 b74) b15
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b6 : v 6 := u5x0 h.g11.c1158 (neg2 b69) b12 b75 b16
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b102 : ¬ v 102 := u3x2 (d11765 v h) (neg2 b106) (neg2 b232)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b76 : ¬ v 76 := u17x0 (d11794 v h) (neg2 b2) b57 (neg2 b59) b17 b24 b15 b173 b209 b245 b12 (neg2 b19) (neg2 b74) (neg2 b40) b71 b33 (neg2 b94)
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b21 : v 21 := u5x1 h.g12.c1339 b17 (neg2 b74) b67 b24
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b64 : v 64 := u5x4 h.g20.c2802 b57 b61 (neg2 b94) b67
  have b68 : v 68 := u5x4 h.g20.c2800 b57 b61 (neg2 b94) b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2801 b57 b61 (neg2 b94) b67
  have b35 : ¬ v 35 := u4x0 h.g8.c690 (neg2 b40) (neg2 b59) (neg2 b64)
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b152 : ¬ v 152 := u3x0 h.g25.c3450 (neg2 b68) b1
  have b188 : ¬ v 188 := u3x0 h.g28.c3682 (neg2 b68) b1
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b38 : ¬ v 38 := u19x0 (d11799 v h) b312 (neg2 b37) (neg2 b21) (neg2 b2) b57 b309 b265 (neg2 b59) (neg2 b6) b24 b16 b15 b12 (neg2 b74) (neg2 b40) b71 b118 (neg2 b232)
  exact u5x5 h.g16.c1942 b35 b73 b38 b75 b76

theorem d11801 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 6 ∨ v 67 ∨ ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 3 ∨ ¬ v 19 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b64 : ¬ v 64 := u4x3 h.g5.c494 (neg2 b19) (neg2 b24) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  exact u5x5 h.g20.c2802 b57 b61 (neg2 b94) b67 b64

theorem d11802 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 67 ∨ ¬ v 21 ∨ ¬ v 5 ∨ ¬ v 24 ∨ v 16 ∨ v 15 ∨ ¬ v 69 ∨ ¬ v 19 ∨ v 105 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b59 : ¬ v 59 := u8x0 (d11801 v h) (neg2 b6) b67 (neg2 b21) (neg2 b24) (neg2 b3) (neg2 b19) (neg2 b94)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b8 : v 8 := u5x0 h.g11.c1221 (neg2 b69) b78 b79 b16
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d11803 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 21 ∨ ¬ v 5 ∨ ¬ v 24 ∨ v 15 ∨ ¬ v 19 ∨ v 71 ∨ v 105 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b2 : v 2 := u4x2 (d7846 v h) b70 b71 b15
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b64 : ¬ v 64 := u4x3 h.g5.c494 (neg2 b19) (neg2 b24) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  exact u5x5 h.g20.c2883 b58 b61 (neg2 b94) b71 b64

theorem d11804 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 5 ∨ ¬ v 24 ∨ v 16 ∨ v 15 ∨ ¬ v 69 ∨ ¬ v 19 ∨ v 71 ∨ v 105 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b70 : v 70 := u9x0 (d11803 v h) (neg2 b21) (neg2 b5) (neg2 b24) b15 (neg2 b19) b71 b105 (neg2 b94)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b67 : v 67 := u12x1 (d11802 v h) (neg2 b6) (neg2 b21) (neg2 b5) (neg2 b24) b16 b15 (neg2 b69) (neg2 b19) b105 (neg2 b25) (neg2 b232)
  have b254 : v 254 := u5x2 (d11798 v h) (neg2 b67) b182 b218 b15
  exact u3x3 h.g33.c4106 (neg2 b254) (neg2 b70) b16

theorem d11805 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 6 ∨ v 21 ∨ v 114 ∨ ¬ v 24 ∨ v 12 ∨ ¬ v 69 ∨ ¬ v 19 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b35 : ¬ v 35 := u4x2 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b40)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b76 : ¬ v 76 := u5x4 h.g12.c1338 b17 b21 (neg2 b74) b67
  have b68 : v 68 := u5x4 h.g12.c1337 b17 b21 (neg2 b74) b67
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b38 : v 38 := u5x2 h.g16.c1945 b35 b73 (neg2 b83) b76
  have b59 : v 59 := u5x0 h.g21.c2908 b73 (neg2 b94) b75 b76
  have b22 : ¬ v 22 := u4x0 h.g5.c419 (neg2 b24) (neg2 b38) (neg2 b40)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b64 : ¬ v 64 := u4x3 h.g5.c494 (neg2 b19) (neg2 b24) (neg2 b59)
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b61 : v 61 := u5x1 h.g20.c2802 b57 (neg2 b94) b67 b64
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b9 : ¬ v 9 := u4x1 h.g2.c183 (neg2 b5) (neg2 b59) (neg2 b61)
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b278 : ¬ v 278 := u2x0 h.g46.c6570 b172
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b280 : ¬ v 280 := u2x0 h.g46.c6586 b244
  have b279 : ¬ v 279 := u3x0 h.g46.c6583 (neg2 b212) b12
  exact u5x5 h.g46.c6594 (neg2 b69) b277 b278 b279 b280

theorem d11806 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 21 ∨ ¬ v 24 ∨ v 16 ∨ v 15 ∨ v 12 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b35 : ¬ v 35 := u4x2 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b40)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b67 : v 67 := u12x0 (d11805 v h) (neg2 b6) b21 b114 (neg2 b24) b12 (neg2 b69) (neg2 b19) (neg2 b74) (neg2 b40) b73 (neg2 b94)
  have b115 : ¬ v 115 := u3x0 h.g23.c3210 (neg2 b67) b1
  have b7 : v 7 := u4x1 (d7903 v h) b78 b15 (neg2 b67)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b23 : v 23 := u5x3 h.g12.c1343 b17 b21 (neg2 b74) b68
  have b14 : v 14 := u5x3 h.g11.c1245 b8 (neg2 b69) b12 b16
  exact u4x4 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b19) (neg2 b23)

theorem d11808 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 139 ∨ v 211 ∨ v 247 ∨ ¬ v 75 ∨ v 6 ∨ v 209 ∨ v 245 ∨ v 12 ∨ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inl z))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d11809 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 15 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b24 : v 24 := u11x0 (d11800 v h) b16 b15 b12 (neg2 b69) (neg2 b74) (neg2 b40) b71 b33 b73 (neg2 b232)
  have b35 : ¬ v 35 := u4x2 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b40)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b21 : ¬ v 21 := u11x0 (d11804 v h) (neg2 b5) (neg2 b24) b16 b15 (neg2 b69) (neg2 b19) b71 b105 (neg2 b25) (neg2 b232)
  have b6 : ¬ v 6 := u12x0 (d11806 v h) b21 (neg2 b24) b16 b15 b12 (neg2 b69) (neg2 b74) (neg2 b40) b73 (neg2 b25) (neg2 b232)
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b75 : v 75 := u5x3 h.g10.c1131 b6 b73 b12 b16
  have b2 : v 2 := u4x2 (d7846 v h) b70 b71 b15
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b72 : v 72 := u5x4 h.g12.c1418 b18 b21 (neg2 b74) b71
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b22 : v 22 := u10x0 (d11808 v h) b139 b211 b247 (neg2 b75) b6 b209 b245 b12 b137
  have b17 : ¬ v 17 := u4x0 h.g4.c369 (neg2 b22) (neg2 b25) (neg2 b30)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : v 68 := u5x4 h.g12.c1340 b17 b21 (neg2 b74) (neg2 b75)
  exact u4x4 (d8545 v h) b1 (neg2 b68) b114 b115

theorem d11810 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 21 ∨ ¬ v 16 ∨ v 15 ∨ v 12 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b35 : ¬ v 35 := u4x2 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b40)
  have b17 : ¬ v 17 := u4x2 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b24)
  have b6 : ¬ v 6 := u4x0 h.g2.c214 (neg2 b16) (neg2 b19) (neg2 b24)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b2 : v 2 := u4x2 (d7846 v h) b70 b71 b15
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b72 : v 72 := u5x4 h.g12.c1418 b18 b21 (neg2 b74) b71
  have b75 : v 75 := u5x3 h.g11.c1157 b6 (neg2 b69) b12 (neg2 b72)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : v 68 := u5x4 h.g12.c1340 b17 b21 (neg2 b74) (neg2 b75)
  exact u4x4 (d8545 v h) b1 (neg2 b68) b114 b115

theorem d11811 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 16 ∨ v 15 ∨ v 12 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b24 : ¬ v 24 := u10x0 (d11810 v h) b21 (neg2 b16) b15 b12 (neg2 b69) (neg2 b74) (neg2 b40) b71 (neg2 b232)
  have b75 : ¬ v 75 := u4x2 (d10805 v h) b24 (neg2 b74) b15
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b18 : v 18 := u5x0 h.g12.c1420 b21 (neg2 b74) b71 b24
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b17 : v 17 := u5x0 h.g12.c1339 b21 (neg2 b74) b67 b24
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b102 : ¬ v 102 := u3x2 (d11765 v h) (neg2 b106) (neg2 b232)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b72 : ¬ v 72 := u5x4 h.g10.c1130 b6 b73 b12 b75
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b61 : v 61 := u5x1 h.g20.c2881 b58 (neg2 b94) b71 b72
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : ¬ v 34 := u4x1 (d10305 v h) (neg2 b19) b5 (neg2 b18)
  have b37 : ¬ v 37 := u4x1 h.g8.c687 (neg2 b35) (neg2 b59) (neg2 b61)
  exact u5x5 h.g16.c1897 b34 b37 b70 b71 b72

theorem d11812 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 75 ∨ ¬ v 21 ∨ v 12 ∨ ¬ v 19 ∨ v 71 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b102 : ¬ v 102 := u3x2 (d11765 v h) (neg2 b106) (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b72 : ¬ v 72 := u5x4 h.g10.c1130 b6 b73 b12 b75
  have b58 : v 58 := u5x0 h.g20.c2881 b61 (neg2 b94) b71 b72
  have b5 : ¬ v 5 := u4x1 h.g2.c176 (neg2 b2) (neg2 b58) (neg2 b59)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b34 : ¬ v 34 := u4x0 h.g8.c680 (neg2 b35) (neg2 b58) (neg2 b59)
  exact u5x5 h.g16.c1897 b34 b37 b70 b71 b72

theorem d11813 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 21 ∨ ¬ v 16 ∨ v 15 ∨ v 12 ∨ ¬ v 3 ∨ ¬ v 74 ∨ v 71 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b75 : ¬ v 75 := u4x2 (d10805 v h) b24 (neg2 b74) b15
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b6 : v 6 := u8x0 (d11812 v h) b75 (neg2 b21) b12 (neg2 b19) b71 b73 (neg2 b232)
  have b64 : ¬ v 64 := u4x3 h.g4.c354 (neg2 b6) (neg2 b16) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  exact u5x5 h.g20.c2802 b57 b61 (neg2 b94) b67 b64

theorem d11814 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b16 : v 16 := u10x0 (d11809 v h) b15 (neg2 b69) (neg2 b74) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b21 : v 21 := u10x0 (d11811 v h) (neg2 b16) b15 b12 (neg2 b69) (neg2 b74) (neg2 b40) b71 b73 (neg2 b232)
  have b24 : v 24 := u10x0 (d11813 v h) (neg2 b21) (neg2 b16) b15 b12 (neg2 b3) (neg2 b74) b71 b73 (neg2 b232)
  have b35 : ¬ v 35 := u4x2 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b40)
  have b6 : ¬ v 6 := u4x0 h.g2.c214 (neg2 b16) (neg2 b19) (neg2 b24)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  exact u9x9 (d11803 v h) b70 (neg2 b21) (neg2 b5) (neg2 b24) b15 (neg2 b19) b71 b105 (neg2 b94)

theorem d11815 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b35 : ¬ v 35 := u4x2 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b40)
  have b5 : ¬ v 5 := u4x0 h.g0.c46 (neg2 b15) (neg2 b19) (neg2 b24)
  exact u3x3 (d8738 v h) b35 b5 (neg2 b19)

theorem d11816 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 37 ∨ ¬ v 21 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b15 : v 15 := u9x0 (d11814 v h) (neg2 b69) (neg2 b74) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b75 : v 75 := u8x1 (d11812 v h) b6 (neg2 b21) b12 (neg2 b19) b71 b73 (neg2 b232)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b72 : v 72 := u5x4 h.g16.c1897 b34 b37 b70 b71
  have b84 : ¬ v 84 := u5x4 h.g16.c1898 b34 b37 b70 b71
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b22 : v 22 := u10x0 (d11808 v h) b139 b211 b247 (neg2 b75) b6 b209 b245 b12 b137
  have b17 : ¬ v 17 := u4x0 h.g4.c369 (neg2 b22) (neg2 b25) (neg2 b30)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d11818 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 1 ∨ v 114 ∨ ¬ v 6 ∨ v 66 ∨ ¬ v 35 ∨ ¬ v 21 ∨ ¬ v 3 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 33 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b64 : ¬ v 64 := u4x3 h.g8.c690 (neg2 b35) (neg2 b40) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b67 : v 67 := u5x3 h.g20.c2802 b57 b61 (neg2 b94) b64
  have b63 : v 63 := u5x3 h.g20.c2799 b57 b61 b66 b64
  have b116 : v 116 := u4x1 (d7748 v h) b1 b114 (neg2 b67)
  have b39 : ¬ v 39 := u4x1 h.g8.c689 (neg2 b35) (neg2 b59) (neg2 b63)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u5x5 h.g15.c1823 b33 b37 b66 b39 (neg2 b84)

theorem d11819 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 114 ∨ ¬ v 6 ∨ v 66 ∨ v 5 ∨ ¬ v 21 ∨ ¬ v 3 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 33 ∨ v 105 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b59 : ¬ v 59 := u12x0 (d11818 v h) b1 b114 (neg2 b6) b66 (neg2 b35) (neg2 b21) (neg2 b3) (neg2 b19) (neg2 b40) b33 (neg2 b94)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  exact u4x4 (d8545 v h) b1 (neg2 b68) b114 b115

theorem d11820 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 21 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b6 : v 6 := u11x0 (d11816 v h) b37 (neg2 b21) (neg2 b69) (neg2 b74) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b1 : v 1 := u12x0 (d11819 v h) b114 (neg2 b6) b66 b5 (neg2 b21) (neg2 b3) (neg2 b19) (neg2 b40) b33 b105 (neg2 b94)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b68 : ¬ v 68 := u4x3 (d7863 v h) b71 b2 b11
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d11821 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 253 ∨ v 16 ∨ v 217 ∨ v 254 ∨ v 218 ∨ v 146 ∨ v 24 ∨ v 145 ∨ v 105 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b145 : ¬ v 145 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d11822 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 21 ∨ ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 74 ∨ v 71 ∨ v 105 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b102 : ¬ v 102 := u3x0 h.g22.c3104 (neg2 b74) b18
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b64 : ¬ v 64 := u4x3 h.g2.c186 (neg2 b5) (neg2 b15) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  exact u5x5 h.g20.c2883 b58 b61 (neg2 b94) b71 b64

theorem d11823 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b15 : v 15 := u9x0 (d11814 v h) (neg2 b69) (neg2 b74) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b24 : ¬ v 24 := u4x0 (d11815 v h) (neg2 b15) (neg2 b19) (neg2 b40)
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b5 : v 5 := u10x0 (d11820 v h) (neg2 b21) (neg2 b69) (neg2 b74) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b2 : ¬ v 2 := u9x0 (d11822 v h) (neg2 b5) (neg2 b21) (neg2 b15) (neg2 b19) (neg2 b74) b71 b105 (neg2 b94)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b217 : ¬ v 217 := u4x0 (d10790 v h) (neg2 b6) (neg2 b69) (neg2 b5)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b253 : ¬ v 253 := u3x0 h.g33.c4098 (neg2 b69) b16
  exact u11x11 (d11821 v h) b2 b253 b16 b217 b254 b218 b146 b24 b145 b105 (neg2 b232)

theorem d11824 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 21 ∨ v 24 ∨ ¬ v 3 ∨ ¬ v 74 ∨ v 105 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  exact u5x5 h.g12.c1342 b17 b21 (neg2 b74) (neg2 b75) b24

theorem d11825 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 37 ∨ ¬ v 35 ∨ v 66 ∨ v 1 ∨ v 21 ∨ v 24 ∨ ¬ v 19 ∨ ¬ v 74 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b23 : v 23 := u5x3 h.g12.c1345 b17 b21 (neg2 b74) b24
  have b67 : v 67 := u5x3 h.g12.c1339 b17 b21 (neg2 b74) b24
  have b39 : ¬ v 39 := u4x3 h.g4.c409 (neg2 b19) (neg2 b23) (neg2 b35)
  have b115 : ¬ v 115 := u3x0 h.g23.c3210 (neg2 b67) b1
  have b68 : v 68 := u5x4 h.g15.c1822 b33 b37 b66 b39
  exact u4x4 (d8545 v h) b1 (neg2 b68) b114 b115

theorem d11826 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b15 : v 15 := u9x0 (d11814 v h) (neg2 b69) (neg2 b74) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b24 : ¬ v 24 := u4x0 (d11815 v h) (neg2 b15) (neg2 b19) (neg2 b40)
  have b21 : ¬ v 21 := u9x0 (d11823 v h) (neg2 b69) (neg2 b74) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b18 : v 18 := u5x0 h.g12.c1420 b21 (neg2 b74) b71 b24
  have b102 : ¬ v 102 := u7x0 (d11824 v h) b21 b24 (neg2 b3) (neg2 b74) b105 (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b64 : ¬ v 64 := u4x3 h.g8.c690 (neg2 b35) (neg2 b40) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b61 : v 61 := u5x1 h.g20.c2883 b58 (neg2 b94) b71 b64
  have b37 : ¬ v 37 := u4x1 h.g8.c687 (neg2 b35) (neg2 b59) (neg2 b61)
  have b17 : v 17 := u10x0 (d11825 v h) b37 (neg2 b35) b66 b1 b21 b24 (neg2 b19) (neg2 b74) b33
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b84 : ¬ v 84 := u5x4 h.g16.c1898 b34 b37 b70 b71
  have b72 : v 72 := u5x4 h.g16.c1897 b34 b37 b70 b71
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b75 : v 75 := u5x3 h.g11.c1157 b6 (neg2 b69) b12 (neg2 b72)
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  exact u10x10 (d11808 v h) b22 b139 b211 b247 (neg2 b75) b6 b209 b245 b12 b137

theorem d11827 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 79 ∨ v 78 ∨ ¬ v 20 ∨ v 3 ∨ ¬ v 107 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 19 ∨ v 33 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b68 : ¬ v 68 := u4x2 (d7899 v h) b79 b78 b7
  exact u7x7 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33 (neg2 b35)

theorem d11828 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 2 ∨ v 60 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 17 ∨ v 3 ∨ ¬ v 18 ∨ ¬ v 19 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b34 : ¬ v 34 := u4x1 (d10305 v h) (neg2 b19) b5 (neg2 b18)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b44 : v 44 := u5x2 h.g39.c5009 b8 b36 b194 b60
  exact u4x4 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d11829 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 15 ∨ ¬ v 102 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 33 ∨ v 105 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b24 : ¬ v 24 := u4x0 (d11815 v h) (neg2 b15) (neg2 b19) (neg2 b40)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b59 : ¬ v 59 := u4x3 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b58)
  have b3 : ¬ v 3 := u7x3 (d11824 v h) (neg2 b102) b21 b24 (neg2 b74) b105 (neg2 b232)
  have b17 : v 17 := u5x0 h.g12.c1342 b21 (neg2 b74) (neg2 b75) b24
  have b20 : v 20 := u5x0 h.g13.c1504 b21 (neg2 b74) (neg2 b75) b24
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b2 : ¬ v 2 := u11x0 (d11827 v h) b79 b78 (neg2 b20) b3 (neg2 b107) (neg2 b6) (neg2 b18) (neg2 b19) b33 (neg2 b232)
  have b5 : v 5 := u10x0 (d11828 v h) b2 b60 b8 (neg2 b20) (neg2 b17) b3 (neg2 b18) (neg2 b19) b33
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b51 : v 51 := u5x3 h.g38.c4834 b27 b35 b168 b59
  have b204 : v 204 := u5x3 h.g38.c4828 b27 b35 b168 b59
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b240 : ¬ v 240 := u5x2 (d10444 v h) b8 b306 (neg2 b204) b3
  exact u5x5 h.g36.c4543 b26 b132 (neg2 b158) b50 b240

theorem d11830 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 2 ∨ v 3 ∨ v 205 ∨ v 169 ∨ ¬ v 21 ∨ ¬ v 15 ∨ v 242 ∨ ¬ v 107 ∨ ¬ v 18 ∨ ¬ v 70 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 81 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b67 : v 67 := u5x3 h.g10.c1095 b3 b10 (neg2 b70) b16
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b37 : v 37 := u9x8 (d10768 v h) (neg2 b84) b206 b170 b242 b241 b205 b169 b136
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  exact u3x3 h.g26.c3487 (neg2 b157) (neg2 b84) b34

theorem d11831 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 3 ∨ v 10 ∨ ¬ v 107 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 19 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  exact u5x5 h.g10.c1095 b3 b10 (neg2 b70) b67 b16

theorem d11832 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 205 ∨ v 169 ∨ ¬ v 21 ∨ ¬ v 15 ∨ v 242 ∨ ¬ v 107 ∨ ¬ v 18 ∨ ¬ v 70 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ v 81 ∨ v 105 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inl z))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b5 : v 5 := u8x0 (d11831 v h) b3 b10 (neg2 b107) (neg2 b6) (neg2 b70) (neg2 b19) (neg2 b40)
  have b2 : ¬ v 2 := u9x0 (d11822 v h) (neg2 b5) (neg2 b21) (neg2 b15) (neg2 b19) (neg2 b74) b71 b105 (neg2 b94)
  exact u15x15 (d11830 v h) (neg2 b5) b2 b3 b205 b169 (neg2 b21) (neg2 b15) b242 (neg2 b107) (neg2 b18) (neg2 b70) (neg2 b19) (neg2 b40) b81 (neg2 b232)

theorem d11833 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 2 ∨ v 152 ∨ v 188 ∨ v 224 ∨ v 151 ∨ v 187 ∨ v 186 ∨ v 150 ∨ v 222 ∨ ¬ v 3 ∨ v 61 ∨ ¬ v 21 ∨ v 223 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d11834 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 84 ∨ v 186 ∨ v 150 ∨ v 222 ∨ ¬ v 3 ∨ v 61 ∨ ¬ v 21 ∨ v 223 ∨ ¬ v 107 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 19 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b5 : ¬ v 5 := u17x0 (d11833 v h) b2 b152 b188 b224 b151 b187 b186 b150 b222 (neg2 b3) b61 (neg2 b21) b223 (neg2 b6) (neg2 b18) (neg2 b19)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  exact u5x5 h.g15.c1817 b33 b37 b66 b67 (neg2 b84)

theorem d11835 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 102 ∨ ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ v 33 ∨ v 105 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b59 : ¬ v 59 := u4x3 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b58)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b21 : v 21 := u9x0 (d11829 v h) (neg2 b15) (neg2 b102) (neg2 b74) (neg2 b40) b33 b105 (neg2 b25) (neg2 b232)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b169 : ¬ v 169 := u3x0 h.g26.c3564 (neg2 b94) b61
  have b205 : ¬ v 205 := u3x0 h.g29.c3796 (neg2 b94) b61
  have b3 : v 3 := u15x0 (d11832 v h) b205 b169 (neg2 b21) (neg2 b15) b242 (neg2 b107) (neg2 b18) (neg2 b70) (neg2 b74) (neg2 b40) b71 b81 b105 (neg2 b232)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b2 : v 2 := u15x0 (d11834 v h) (neg2 b84) b186 b150 b222 (neg2 b3) b61 (neg2 b21) b223 (neg2 b107) (neg2 b6) (neg2 b18) (neg2 b102) (neg2 b19) b33
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  exact u12x12 (d11819 v h) b1 b114 (neg2 b6) b66 b5 (neg2 b21) (neg2 b3) (neg2 b19) (neg2 b40) b33 b105 (neg2 b94)

theorem d11836 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b69 : ¬ v 69 := u8x0 (d11826 v h) (neg2 b74) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b59 : ¬ v 59 := u4x3 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b15 : ¬ v 15 := u9x0 (d11835 v h) (neg2 b102) (neg2 b74) (neg2 b40) b71 b33 b105 (neg2 b25) (neg2 b232)
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b24 : v 24 := u4x0 (d10805 v h) (neg2 b74) (neg2 b75) b15
  have b35 : ¬ v 35 := u4x2 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b40)
  have b64 : ¬ v 64 := u4x3 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b58)
  have b34 : ¬ v 34 := u4x2 h.g4.c405 (neg2 b18) (neg2 b24) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b19) (neg2 b24)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b63 : v 63 := u5x3 h.g21.c2916 b59 b73 (neg2 b94) b64
  have b182 : ¬ v 182 := u3x0 h.g27.c3647 (neg2 b94) b64
  have b218 : ¬ v 218 := u3x0 h.g30.c3879 (neg2 b94) b64
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u5x2 h.g9.c797 b2 b69 b71 b15
  have b11 : v 11 := u4x3 (d7864 v h) b71 b2 b15
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b1 : ¬ v 1 := u4x0 h.g0.c61 (neg2 b11) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b21 : ¬ v 21 := u4x0 h.g5.c417 (neg2 b24) (neg2 b37) (neg2 b40)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b17 : v 17 := u5x0 h.g12.c1352 b21 b22 b23 b68
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b48 : v 48 := u5x2 h.g44.c6175 b16 b122 (neg2 b220) b230
  exact u4x4 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41) (neg2 b48)

theorem d11837 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 18 ∨ ¬ v 5 ∨ v 2 ∨ v 3 ∨ v 21 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b59 : ¬ v 59 := u4x3 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b58)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b11 : v 11 := u4x3 (d7864 v h) b71 b2 b15
  have b27 : ¬ v 27 := u4x2 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b30)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b20 : ¬ v 20 := u4x3 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19)
  have b76 : ¬ v 76 := u5x4 h.g13.c1494 b20 b21 b78 (neg2 b75)
  have b24 : v 24 := u5x4 h.g13.c1495 b20 b21 b78 (neg2 b75)
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b34 : ¬ v 34 := u4x2 h.g4.c405 (neg2 b18) (neg2 b24) (neg2 b40)
  have b62 : ¬ v 62 := u4x2 h.g7.c614 (neg2 b30) (neg2 b31) (neg2 b63)
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d11838 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 5 ∨ v 2 ∨ v 3 ∨ v 21 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b15 : v 15 := u13x0 (d11837 v h) (neg2 b18) (neg2 b5) b2 b3 b21 (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b24 : ¬ v 24 := u4x0 (d11815 v h) (neg2 b15) (neg2 b19) (neg2 b40)
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b17 : v 17 := u5x0 h.g12.c1333 b21 b66 (neg2 b75) b24
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b20 : v 20 := u5x0 h.g13.c1513 b21 b22 (neg2 b75) b24
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b77 : v 77 := u5x1 h.g11.c1194 b8 b78 b79 b16
  have b217 : v 217 := u11x3 (d11821 v h) b2 b253 b16 b254 b218 b146 b24 b145 b105 (neg2 b232)
  have b32 : ¬ v 32 := u7x3 (d7587 v h) b71 b72 b26 b69 b2 (neg2 b15)
  exact u3x3 h.g30.c3868 (neg2 b217) (neg2 b77) b32

theorem d11839 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 18 ∨ v 66 ∨ v 69 ∨ v 21 ∨ ¬ v 75 ∨ v 71 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b22 : v 22 := u5x2 h.g12.c1375 b18 b69 b71 b24
  have b17 : v 17 := u5x0 h.g12.c1333 b21 b66 (neg2 b75) b24
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d11840 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 2 ∨ v 3 ∨ v 21 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b18 : ¬ v 18 := u12x0 (d11838 v h) (neg2 b5) b2 b3 b21 (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b24 : v 24 := u9x0 (d11839 v h) b18 b66 b69 b21 (neg2 b75) b71 (neg2 b30) (neg2 b25)
  have b35 : ¬ v 35 := u4x2 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g0.c46 (neg2 b5) (neg2 b19) (neg2 b24)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b11 : v 11 := u4x3 (d7864 v h) b71 b2 b15
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : v 72 := u5x4 h.g12.c1376 b18 b69 b22 (neg2 b75)
  exact u3x3 h.g23.c3219 (neg2 b116) (neg2 b72) b3

theorem d11841 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 3 ∨ v 21 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b5 : ¬ v 5 := u11x0 (d11840 v h) b2 b3 b21 (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b10 : v 10 := u8x2 (d11831 v h) b5 b3 (neg2 b107) (neg2 b6) (neg2 b70) (neg2 b19) (neg2 b40)
  have b24 : ¬ v 24 := u4x1 h.g4.c410 (neg2 b19) (neg2 b35) (neg2 b40)
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b17 : v 17 := u5x0 h.g12.c1330 b21 b66 b67 b24
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b18 : v 18 := u9x1 (d11839 v h) b24 b66 b69 b21 (neg2 b75) b71 (neg2 b30) (neg2 b25)
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b13 : v 13 := u5x3 h.g9.c874 b5 b73 b74 (neg2 b68)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b34 : ¬ v 34 := u4x1 (d10305 v h) (neg2 b19) b5 (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g1.c82 (neg2 b11) (neg2 b13) (neg2 b30)
  have b38 : v 38 := u8x2 (d10354 v h) b37 b71 b67 b33 b34 b4 b2
  have b32 : v 32 := u5x4 h.g14.c1688 b27 b73 b74 b31
  exact u4x4 h.g6.c531 (neg2 b30) (neg2 b32) (neg2 b38) (neg2 b40)

theorem d11842 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 2 ∨ v 3 ∨ v 21 ∨ ¬ v 19 ∨ ¬ v 107 ∨ ¬ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b24 : ¬ v 24 := u4x1 h.g4.c410 (neg2 b19) (neg2 b35) (neg2 b40)
  have b17 : v 17 := u5x0 h.g12.c1330 b21 b66 b67 b24
  have b18 : v 18 := u9x1 (d11839 v h) b24 b66 b69 b21 (neg2 b75) b71 (neg2 b30) (neg2 b25)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b20 : v 20 := u5x0 h.g13.c1513 b21 b22 (neg2 b75) b24
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  exact u11x11 (d11827 v h) (neg2 b2) b79 b78 (neg2 b20) b3 (neg2 b107) (neg2 b6) (neg2 b18) (neg2 b19) b33 (neg2 b232)

theorem d11843 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 266 ∨ v 59 ∨ ¬ v 5 ∨ ¬ v 262 ∨ ¬ v 19 ∨ ¬ v 6 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u4x0 h.g4.c369 (neg2 b22) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b19) (neg2 b22)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  exact u3x3 h.g50.c6987 (neg2 b328) (neg2 b199) b59

theorem d11844 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 21 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b2 : v 2 := u10x0 (d11841 v h) b3 b21 (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b5 : v 5 := u12x0 (d11842 v h) (neg2 b2) b3 b21 (neg2 b19) (neg2 b107) (neg2 b40) b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b22 : ¬ v 22 := u10x0 (d11843 v h) b266 b59 (neg2 b5) (neg2 b262) (neg2 b19) (neg2 b6) (neg2 b30) (neg2 b25) (neg2 b94)
  have b24 : v 24 := u5x4 h.g12.c1378 b18 b69 b22 (neg2 b75)
  have b72 : v 72 := u5x4 h.g12.c1376 b18 b69 b22 (neg2 b75)
  have b35 : ¬ v 35 := u4x2 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b40)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d11845 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 59 ∨ ¬ v 5 ∨ v 17 ∨ v 27 ∨ ¬ v 19 ∨ v 74 ∨ ¬ v 40 ∨ v 71 ∨ v 81 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b35 : ¬ v 35 := u4x2 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g0.c46 (neg2 b5) (neg2 b19) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b19) (neg2 b24)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b69 : ¬ v 69 := u5x1 h.g11.c1221 b8 b78 b79 b16
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b34 : ¬ v 34 := u4x0 h.g8.c684 (neg2 b39) (neg2 b58) (neg2 b63)
  have b38 : ¬ v 38 := u4x2 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b39)
  exact u5x5 h.g15.c1862 b34 b69 b38 b71 (neg2 b84)

theorem d11846 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 2 ∨ v 17 ∨ v 27 ∨ v 21 ∨ ¬ v 19 ∨ v 74 ∨ ¬ v 40 ∨ v 71 ∨ v 81 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b24 : ¬ v 24 := u13x0 (d11845 v h) b59 (neg2 b5) b17 b27 (neg2 b19) b74 (neg2 b40) b71 b81 (neg2 b30) b73 (neg2 b232)
  have b22 : v 22 := u5x2 h.g13.c1429 b18 b21 b71 b24
  have b66 : v 66 := u5x2 h.g12.c1333 b17 b21 (neg2 b75) b24
  have b20 : v 20 := u5x0 h.g13.c1495 b21 b78 (neg2 b75) b24
  have b116 : v 116 := u4x1 (d8280 v h) b1 b115 (neg2 b66)
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b15 : v 15 := u4x3 (d7909 v h) b79 (neg2 b66) b7
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b36 : v 36 := u3x2 h.g22.c3188 (neg2 b112) (neg2 b84)
  have b69 : ¬ v 69 := u5x1 h.g11.c1221 b8 b78 b79 b16
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  exact u4x4 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d11847 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 17 ∨ v 21 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 40 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b24 : ¬ v 24 := u4x1 h.g4.c410 (neg2 b19) (neg2 b35) (neg2 b40)
  exact u5x5 h.g12.c1333 b17 b21 b66 (neg2 b75) b24

theorem d11848 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b3 : v 3 := u9x0 (d11844 v h) b21 (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b5 : v 5 := u7x0 (d11847 v h) b17 b21 (neg2 b19) (neg2 b75) (neg2 b40) (neg2 b232)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b2 : ¬ v 2 := u13x1 (d11846 v h) (neg2 b5) b17 b27 b21 (neg2 b19) b74 (neg2 b40) b71 b81 (neg2 b30) b73 (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b24 : v 24 := u5x4 h.g12.c1333 b17 b21 b66 (neg2 b75)
  have b68 : v 68 := u5x4 h.g12.c1331 b17 b21 b66 (neg2 b75)
  have b35 : ¬ v 35 := u4x2 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b40)
  have b114 : v 114 := u4x2 (d8545 v h) b1 (neg2 b68) b115
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  exact u2x2 h.g23.c3201 (neg2 b114) b82

theorem d11849 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 5 ∨ v 79 ∨ v 78 ∨ v 12 ∨ v 10 ∨ ¬ v 19 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : ¬ v 15 := u4x1 h.g0.c46 (neg2 b5) (neg2 b19) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b19) (neg2 b24)
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b8 : v 8 := u5x0 h.g12.c1266 b10 b12 b79 b16
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d11850 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 5 ∨ v 2 ∨ v 79 ∨ v 78 ∨ v 12 ∨ v 10 ∨ ¬ v 19 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 75 ∨ v 71 ∨ v 128 ∨ ¬ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b24 : ¬ v 24 := u8x0 (d11849 v h) (neg2 b5) b79 b78 b12 b10 (neg2 b19) (neg2 b6)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b11 : v 11 := u4x3 (d7864 v h) b71 b2 b15
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b28 : ¬ v 28 := u4x2 h.g0.c76 (neg2 b7) (neg2 b11) (neg2 b30)
  have b20 : ¬ v 20 := u4x3 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b77 : v 77 := u5x1 h.g13.c1456 b20 b22 b79 b24
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b80 : v 80 := u5x4 h.g12.c1264 b8 b10 b12 b79
  have b200 : ¬ v 200 := u3x0 h.g29.c3760 (neg2 b77) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  exact u4x4 h.g38.c4853 b132 b168 b204 b240

theorem d11851 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 2 ∨ v 17 ∨ v 27 ∨ v 12 ∨ v 10 ∨ ¬ v 19 ∨ v 74 ∨ ¬ v 40 ∨ v 71 ∨ v 81 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b24 : ¬ v 24 := u8x0 (d11849 v h) (neg2 b5) b79 b78 b12 b10 (neg2 b19) (neg2 b6)
  have b15 : v 15 := u14x0 (d11850 v h) (neg2 b5) b2 b79 b78 b12 b10 (neg2 b19) (neg2 b6) (neg2 b70) (neg2 b75) b71 b128 (neg2 b30)
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b8 : v 8 := u5x0 h.g12.c1266 b10 b12 b79 b16
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b20 : ¬ v 20 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19)
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b77 : v 77 := u5x1 h.g13.c1438 b20 b78 b79 b24
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b32 : ¬ v 32 := u4x1 h.g6.c532 (neg2 b31) (neg2 b39) (neg2 b40)
  have b217 : ¬ v 217 := u3x0 h.g30.c3868 (neg2 b77) b32
  have b253 : ¬ v 253 := u3x0 h.g33.c4100 (neg2 b77) b32
  exact u11x11 (d11821 v h) b2 b253 b16 b217 b254 b218 b146 b24 b145 b105 (neg2 b232)

theorem d11852 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 17 ∨ v 27 ∨ v 12 ∨ ¬ v 21 ∨ ¬ v 19 ∨ v 74 ∨ ¬ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b5 : ¬ v 5 := u14x0 (d11851 v h) b2 b17 b27 b12 b10 (neg2 b19) b74 (neg2 b40) b71 b81 (neg2 b30) b73 (neg2 b232)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b8 : v 8 := u5x0 h.g12.c1266 b10 b12 b79 b16
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b13 : v 13 := u5x3 h.g9.c874 b5 b73 b74 (neg2 b68)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b31 : ¬ v 31 := u4x3 h.g1.c82 (neg2 b11) (neg2 b13) (neg2 b30)
  have b80 : v 80 := u5x4 h.g17.c2059 b36 b37 b78 b79
  exact u5x5 h.g14.c1687 b27 b73 b74 b31 (neg2 b80)

theorem d11853 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 21 ∨ ¬ v 19 ∨ v 74 ∨ ¬ v 40 ∨ v 33 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b114 : v 114 := u12x1 (d11819 v h) b1 (neg2 b6) b66 b5 (neg2 b21) (neg2 b3) (neg2 b19) (neg2 b40) b33 b105 (neg2 b94)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b57 : v 57 := u3x2 h.g23.c3208 (neg2 b114) (neg2 b94)
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b13 : v 13 := u5x3 h.g9.c874 b5 b73 b74 (neg2 b68)
  have b64 : ¬ v 64 := u4x3 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b58)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  exact u5x5 h.g21.c2907 b59 b73 b74 b63 b64

theorem d11854 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ v 79 ∨ v 78 ∨ v 12 ∨ v 10 ∨ ¬ v 6 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b8 : v 8 := u5x0 h.g12.c1266 b10 b12 b79 b16
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d11855 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b21 : v 21 := u8x0 (d11848 v h) (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b2 : v 2 := u13x0 (d11852 v h) b17 b27 b12 (neg2 b21) (neg2 b19) b74 (neg2 b40) b71 b33 (neg2 b30) b73 (neg2 b232)
  have b5 : v 5 := u10x0 (d11853 v h) (neg2 b2) (neg2 b3) (neg2 b21) (neg2 b19) b74 (neg2 b40) b33 b73 (neg2 b232)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b35 : ¬ v 35 := u8x0 (d11854 v h) (neg2 b5) b79 b78 b12 b10 (neg2 b6) (neg2 b40)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b57 : ¬ v 57 := u7x2 (d11310 v h) b74 b59 b27 b76 b73 (neg2 b25)
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b38 : ¬ v 38 := u4x2 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b39)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b34 : ¬ v 34 := u4x0 h.g8.c684 (neg2 b39) (neg2 b58) (neg2 b63)
  have b69 : v 69 := u5x1 h.g15.c1862 b34 b38 b71 (neg2 b84)
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d11856 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 27 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b3 : ¬ v 3 := u8x0 (d11855 v h) (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b21 : v 21 := u8x0 (d11848 v h) (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b5 : v 5 := u8x0 (d11831 v h) b3 b10 (neg2 b107) (neg2 b6) (neg2 b70) (neg2 b19) (neg2 b40)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b35 : ¬ v 35 := u8x0 (d11854 v h) (neg2 b5) b79 b78 b12 b10 (neg2 b6) (neg2 b40)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b67 : v 67 := u5x3 h.g10.c1093 b3 b10 (neg2 b70) b68
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b223 : ¬ v 223 := u3x0 h.g30.c3906 (neg2 b67) b1
  have b187 : ¬ v 187 := u3x0 h.g28.c3674 (neg2 b67) b1
  have b16 : ¬ v 16 := u4x1 h.g3.c280 (neg2 b14) (neg2 b39) (neg2 b40)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b8 : v 8 := u5x0 h.g12.c1266 b10 b12 b79 b16
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x2 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b39)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d11857 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 19 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b21 : v 21 := u8x0 (d11848 v h) (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b3 : ¬ v 3 := u8x0 (d11855 v h) (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b5 : v 5 := u8x0 (d11831 v h) b3 b10 (neg2 b107) (neg2 b6) (neg2 b70) (neg2 b19) (neg2 b40)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b12 : v 12 := u9x0 (d11856 v h) b27 (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b22 : ¬ v 22 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b19)
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b76 : ¬ v 76 := u8x7 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g3.c250 (neg2 b12) (neg2 b30) (neg2 b31)
  have b68 : v 68 := u5x4 h.g10.c1099 b3 b10 (neg2 b70) b14
  have b72 : ¬ v 72 := u5x4 h.g10.c1100 b3 b10 (neg2 b70) b14
  have b2 : v 2 := u4x1 (d7863 v h) b71 b11 (neg2 b68)
  have b18 : v 18 := u5x0 h.g12.c1376 b69 b22 (neg2 b75) b72
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d11858 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b21 : v 21 := u8x0 (d11848 v h) (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b3 : ¬ v 3 := u8x0 (d11855 v h) (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b5 : v 5 := u8x0 (d11831 v h) b3 b10 (neg2 b107) (neg2 b6) (neg2 b70) (neg2 b19) (neg2 b40)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b27 : v 27 := u8x0 (d11857 v h) (neg2 b19) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b17 : ¬ v 17 := u4x0 h.g4.c366 (neg2 b19) (neg2 b25) (neg2 b27)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c380 (neg2 b19) (neg2 b27) (neg2 b30)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b18 : v 18 := u7x1 (d11173 v h) b22 b11 b176 b69 (neg2 b75) b12
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d11859 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 1 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 3 ∨ v 74 ∨ ¬ v 40 ∨ v 71 ∨ v 81 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b225 : ¬ v 225 := u4x1 (d8250 v h) b1 b275 b274
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b38 : v 38 := u5x1 h.g41.c5480 b11 b153 (neg2 b212) b225
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b35 : ¬ v 35 := u4x2 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b38)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b382 : ¬ v 382 := u2x0 h.g55.c7432 b148
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  have b16 : ¬ v 16 := u4x1 h.g3.c280 (neg2 b14) (neg2 b39) (neg2 b40)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b220 : ¬ v 220 := u3x1 h.g48.c6817 (neg2 b307) b16
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  exact u2x2 h.g32.c4037 (neg2 b243) b96

theorem d11860 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 225 ∨ v 188 ∨ v 9 ∨ ¬ v 10 ∨ v 185 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 107 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b189 : v 189 := u5x3 h.g39.c5152 b9 b37 b153 b225
  have b53 : v 53 := u5x3 h.g40.c5158 b9 b37 b153 b225
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b51 : ¬ v 51 := u4x2 h.g3.c323 (neg2 b6) (neg2 b10) (neg2 b53)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  exact u3x3 h.g22.c3149 (neg2 b107) (neg2 b91) b51

theorem d11861 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 2 ∨ v 72 ∨ ¬ v 10 ∨ ¬ v 27 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 107 ∨ ¬ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b53 : ¬ v 53 := u4x3 h.g3.c323 (neg2 b6) (neg2 b10) (neg2 b51)
  have b54 : ¬ v 54 := u4x3 h.g6.c576 (neg2 b27) (neg2 b30) (neg2 b51)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  exact u5x5 h.g19.c2568 b50 b53 b54 (neg2 b91) b72

theorem d11862 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 92 ∨ v 255 ∨ v 223 ∨ v 72 ∨ v 9 ∨ ¬ v 10 ∨ v 221 ∨ v 185 ∨ v 11 ∨ ¬ v 27 ∨ v 3 ∨ ¬ v 107 ∨ ¬ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b38 : v 38 := u5x1 h.g41.c5480 b11 b153 (neg2 b212) b225
  have b35 : ¬ v 35 := u4x2 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b38)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b379 : ¬ v 379 := u2x0 h.g55.c7407 b148
  have b37 : v 37 := u9x0 (d11860 v h) b225 b188 b9 (neg2 b10) b185 b3 (neg2 b6) (neg2 b107)
  have b16 : ¬ v 16 := u4x1 h.g3.c277 (neg2 b10) (neg2 b37) (neg2 b40)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b381 : v 381 := u4x3 h.g55.c7431 (neg2 b92) b379 b380
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b256 : v 256 := u2x1 h.g55.c7423 (neg2 b381)
  have b50 : v 50 := u5x0 h.g19.c2511 b69 b54 b71 b72
  have b253 : v 253 := u4x1 h.g33.c4120 (neg2 b256) b254 b255
  have b57 : ¬ v 57 := u4x2 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b58)
  have b93 : v 93 := u2x1 h.g33.c4096 (neg2 b253)
  exact u2x2 (d7931 v h) (neg2 b93) b57

theorem d11863 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 10 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 107 ∨ ¬ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b91 : ¬ v 91 := u9x0 (d11861 v h) (neg2 b2) b72 (neg2 b10) (neg2 b27) (neg2 b5) (neg2 b6) (neg2 b107) (neg2 b30)
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b92 : v 92 := u2x1 h.g30.c3830 (neg2 b211)
  have b116 : ¬ v 116 := u19x0 (d11862 v h) (neg2 b92) b255 b223 b72 b9 (neg2 b10) b221 b185 b11 (neg2 b27) b3 (neg2 b107) (neg2 b40) b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  exact u5x5 h.g15.c1861 b34 b69 b38 b71 b72

theorem d11864 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b10 : v 10 := u12x0 (d11859 v h) b1 (neg2 b27) (neg2 b5) b3 b74 (neg2 b40) b71 b81 (neg2 b30) b73 (neg2 b232)
  have b72 : v 72 := u12x0 (d11863 v h) (neg2 b10) (neg2 b27) (neg2 b5) b3 (neg2 b107) (neg2 b40) b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b210 : v 210 := u4x2 h.g30.c3838 (neg2 b212) b209 b211
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b22 : v 22 := u3x2 h.g29.c3825 (neg2 b210) (neg2 b75)
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d11865 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 1 ∨ v 9 ∨ ¬ v 10 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 107 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d11866 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 72 ∨ ¬ v 10 ∨ v 79 ∨ v 78 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 107 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b18 : v 18 := u5x0 h.g12.c1376 b69 b22 (neg2 b75) b72
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b370 : ¬ v 370 := u2x0 h.g54.c7332 b184
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b80 : v 80 := u5x4 h.g17.c2059 b36 b37 b78 b79
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b372 : ¬ v 372 := u2x0 h.g54.c7348 b256
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b371 : v 371 := u5x3 h.g55.c7356 (neg2 b80) b369 b370 b372
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b194 : ¬ v 194 := u3x1 h.g54.c7342 (neg2 b371) b26
  have b24 : v 24 := u3x2 h.g30.c3883 (neg2 b219) (neg2 b75)
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  exact u8x8 (d11193 v h) (neg2 b18) (neg2 b17) b48 b32 b71 (neg2 b41) b69 (neg2 b25)

theorem d11867 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 84 ∨ ¬ v 10 ∨ v 79 ∨ v 78 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b36 : v 36 := u5x0 h.g17.c2060 b37 b78 b79 (neg2 b84)
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d11868 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 188 ∨ v 224 ∨ v 68 ∨ v 1 ∨ ¬ v 10 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 107 ∨ v 71 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b72 : ¬ v 72 := u8x0 (d11865 v h) b1 b9 (neg2 b10) b3 (neg2 b6) (neg2 b107) b33
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b225 : v 225 := u9x1 (d11860 v h) b37 b188 b9 (neg2 b10) b185 b3 (neg2 b6) (neg2 b107)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b59 : v 59 := u3x2 h.g22.c3150 (neg2 b107) (neg2 b95)
  have b66 : v 66 := u5x2 h.g15.c1816 b33 b37 b67 b68
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  exact u5x5 h.g9.c849 b2 b9 (neg2 b66) b71 b72

theorem d11869 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 57 ∨ v 72 ∨ v 69 ∨ ¬ v 58 ∨ ¬ v 75 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  exact u5x5 h.g12.c1376 b18 b69 b22 (neg2 b75) b72

theorem d11870 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 188 ∨ v 224 ∨ v 68 ∨ v 72 ∨ v 221 ∨ v 185 ∨ ¬ v 10 ∨ v 78 ∨ v 27 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 6 ∨ v 74 ∨ ¬ v 40 ∨ v 113 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b59 : v 59 := u3x2 h.g22.c3150 (neg2 b107) (neg2 b95)
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b57 : v 57 := u5x0 h.g20.c2803 b61 (neg2 b94) (neg2 b95) b68
  have b17 : ¬ v 17 := u8x0 (d11869 v h) (neg2 b57) b72 b69 (neg2 b58) (neg2 b75) (neg2 b30) (neg2 b25)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b58)
  have b60 : v 60 := u5x0 h.g21.c3042 b61 b78 b63 b64
  have b36 : ¬ v 36 := u4x1 h.g8.c681 (neg2 b34) (neg2 b58) (neg2 b60)
  have b7 : ¬ v 7 := u4x1 h.g2.c182 (neg2 b5) (neg2 b59) (neg2 b60)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d11871 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 225 ∨ ¬ v 37 ∨ ¬ v 39 ∨ v 188 ∨ v 72 ∨ v 185 ∨ v 27 ∨ ¬ v 5 ∨ v 3 ∨ v 74 ∨ ¬ v 40 ∨ v 71 ∨ v 113 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b38 : ¬ v 38 := u4x2 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b39)
  have b34 : v 34 := u5x0 h.g15.c1861 b69 b38 b71 b72
  have b64 : ¬ v 64 := u4x3 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b58)
  have b63 : ¬ v 63 := u4x3 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b60 : v 60 := u5x0 h.g21.c3045 b61 (neg2 b94) b79 b64
  have b59 : v 59 := u5x0 h.g21.c2914 b73 (neg2 b94) b63 b76
  have b36 : ¬ v 36 := u4x1 h.g8.c681 (neg2 b34) (neg2 b58) (neg2 b60)
  have b7 : ¬ v 7 := u4x1 h.g2.c182 (neg2 b5) (neg2 b59) (neg2 b60)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d11872 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 10 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b27 : ¬ v 27 := u9x0 (d11864 v h) (neg2 b5) b3 (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : ¬ v 19 := u7x0 (d11858 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b72 : ¬ v 72 := u8x0 (d11865 v h) b1 b9 (neg2 b10) b3 (neg2 b6) (neg2 b107) b33
  have b115 : ¬ v 115 := u14x0 (d11866 v h) b72 (neg2 b10) b79 b78 (neg2 b5) b3 (neg2 b6) (neg2 b58) (neg2 b107) (neg2 b40) b71 (neg2 b30) (neg2 b25)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b35 : ¬ v 35 := u8x0 (d11867 v h) (neg2 b84) (neg2 b10) b79 b78 (neg2 b5) (neg2 b6) (neg2 b40)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b37 : v 37 := u13x0 (d11868 v h) b188 b224 b68 b1 (neg2 b10) (neg2 b5) b3 (neg2 b6) (neg2 b58) (neg2 b107) b71 b33
  have b16 : ¬ v 16 := u4x1 h.g3.c277 (neg2 b10) (neg2 b37) (neg2 b40)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b95 : ¬ v 95 := u20x0 (d11870 v h) b188 b224 b68 b72 b221 b185 (neg2 b10) b78 b27 (neg2 b5) b3 (neg2 b6) b74 (neg2 b40) b113 (neg2 b30) b73 (neg2 b25) (neg2 b94)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b17 : v 17 := u17x0 (d11871 v h) b225 (neg2 b37) (neg2 b39) b188 b72 b185 b27 (neg2 b5) b3 b74 (neg2 b40) b71 b113 (neg2 b30) b73 (neg2 b94)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b57 : ¬ v 57 := u8x1 (d11869 v h) (neg2 b17) b72 b69 (neg2 b58) (neg2 b75) (neg2 b30) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b307 : ¬ v 307 := u3x0 h.g48.c6817 (neg2 b220) b16
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  have b38 : ¬ v 38 := u4x3 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37)
  exact u11x11 (d11496 v h) (neg2 b176) b197 b196 b255 b254 (neg2 b84) b22 b62 b38 b59 b35

theorem d11873 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 107 ∨ ¬ v 40 ∨ v 71 ∨ v 113 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b72 : v 72 := u5x1 (d11265 v h) (neg2 b1) (neg2 b30) b71 (neg2 b25)
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b35 : ¬ v 35 := u4x2 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b40)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d11874 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 10 ∨ v 1 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b67 : v 67 := u5x3 h.g10.c1094 b3 b10 (neg2 b70) (neg2 b72)
  exact u4x4 (d7748 v h) b1 b116 b114 (neg2 b67)

theorem d11875 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 10 ∨ v 1 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 107 ∨ ¬ v 40 ∨ v 113 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  exact u4x4 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35) (neg2 b40)

theorem d11876 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 3 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b27 : ¬ v 27 := u9x0 (d11864 v h) (neg2 b5) b3 (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b1 : ¬ v 1 := u9x0 (d11873 v h) (neg2 b5) b3 (neg2 b107) (neg2 b40) b71 b113 (neg2 b30) (neg2 b25)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b10 : ¬ v 10 := u10x1 (d11872 v h) b1 (neg2 b5) b3 (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b116 : v 116 := u8x0 (d11875 v h) b10 b1 b3 (neg2 b6) (neg2 b107) (neg2 b40) b113
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b67 : v 67 := u5x3 h.g10.c1093 b3 b10 (neg2 b70) b68
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b223 : ¬ v 223 := u3x0 h.g30.c3906 (neg2 b67) b1
  have b187 : ¬ v 187 := u3x0 h.g28.c3674 (neg2 b67) b1
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b16 : ¬ v 16 := u4x1 h.g3.c280 (neg2 b14) (neg2 b39) (neg2 b40)
  have b8 : v 8 := u5x0 h.g12.c1257 b10 (neg2 b70) b79 b16
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x2 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b39)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d11878 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 102 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b59 : v 59 := u3x2 h.g26.c3506 (neg2 b160) (neg2 b94)
  have b42 : v 42 := u3x2 h.g22.c3107 (neg2 b102) (neg2 b86)
  have b43 : v 43 := u3x2 h.g31.c3969 (neg2 b232) (neg2 b86)
  exact u4x4 h.g8.c736 (neg2 b42) (neg2 b43) (neg2 b58) (neg2 b59)

theorem d11881 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 5 ∨ v 3 ∨ ¬ v 107 ∨ v 33 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b35 : ¬ v 35 := u7x6 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d11882 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : ¬ v 19 := u7x0 (d11858 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b5 : ¬ v 5 := u8x0 (d11876 v h) b3 (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b198 : ¬ v 198 := u6x0 (d11881 v h) b5 b3 (neg2 b107) b33 (neg2 b232)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b35 : ¬ v 35 := u7x6 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d11883 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 84 ∨ ¬ v 107 ∨ v 81 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d11885 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ v 76 ∨ ¬ v 37 ∨ v 67 ∨ v 27 ∨ v 74 ∨ ¬ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b64 : ¬ v 64 := u4x3 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b57 : v 57 := u5x0 h.g20.c2802 b61 (neg2 b94) b67 b64
  exact u7x7 (d11310 v h) b74 b59 (neg2 b57) b27 b76 b73 (neg2 b25)

theorem d11886 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 11 ∨ ¬ v 7 ∨ v 76 ∨ ¬ v 266 ∨ v 272 ∨ ¬ v 37 ∨ v 67 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b3 : v 3 := u7x0 (d11882 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b35 : v 35 := u5x0 (d11883 v h) b84 (neg2 b107) b81 (neg2 b232)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b8 : v 8 := u5x0 h.g12.c1257 b10 (neg2 b70) b79 b16
  have b34 : ¬ v 34 := u11x0 (d11885 v h) (neg2 b35) b76 (neg2 b37) b67 b27 b74 (neg2 b40) b73 (neg2 b25) (neg2 b94)
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b72 : ¬ v 72 := u3x1 h.g30.c3832 (neg2 b211) b12
  have b60 : v 60 := u3x2 h.g50.c6988 (neg2 b328) (neg2 b204)
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  exact u4x4 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58) (neg2 b60)

theorem d11887 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 8 ∨ v 146 ∨ v 254 ∨ v 218 ∨ ¬ v 84 ∨ v 305 ∨ v 245 ∨ v 209 ∨ v 173 ∨ ¬ v 77 ∨ v 80 ∨ ¬ v 266 ∨ ¬ v 37 ∨ v 78 ∨ ¬ v 3 ∨ ¬ v 70 ∨ ¬ v 75 ∨ ¬ v 40 ∨ v 145 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b145 : ¬ v 145 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b21 : v 21 := u5x1 h.g13.c1493 b20 b78 (neg2 b75) b80
  have b38 : v 38 := u10x9 (d11346 v h) (neg2 b84) b173 b209 b210 b174 b246 b305 b245 (neg2 b70)
  have b24 : ¬ v 24 := u4x1 h.g5.c417 (neg2 b21) (neg2 b37) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g6.c531 (neg2 b30) (neg2 b38) (neg2 b40)
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b217 : ¬ v 217 := u3x0 h.g30.c3868 (neg2 b77) b32
  have b253 : ¬ v 253 := u3x0 h.g33.c4100 (neg2 b77) b32
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d11888 (v : Nat → Prop) (h : Inputs v) : v 267 ∨ ¬ v 37 ∨ v 5 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : ¬ v 267 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b3 : v 3 := u7x0 (d11882 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : ¬ v 19 := u7x0 (d11858 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b76 : ¬ v 76 := u3x1 h.g26.c3518 (neg2 b162) b19
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b84 : v 84 := u14x0 (d11886 v h) b11 (neg2 b7) b76 (neg2 b266) b272 (neg2 b37) b67 (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b35 : v 35 := u3x2 h.g26.c3520 (neg2 b162) (neg2 b84)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b34 : ¬ v 34 := u11x0 (d11885 v h) (neg2 b35) b76 (neg2 b37) b67 b27 b74 (neg2 b40) b73 (neg2 b25) (neg2 b94)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b8 : v 8 := u5x0 h.g12.c1257 b10 (neg2 b70) b79 b16
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b17 : ¬ v 17 := u22x0 (d11887 v h) (neg2 b8) b146 b254 b218 (neg2 b84) b305 b245 b209 b173 (neg2 b77) b80 (neg2 b266) (neg2 b37) b78 (neg2 b3) (neg2 b70) (neg2 b75) (neg2 b40) b145 (neg2 b30) (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  exact u7x7 (d11318 v h) b74 b43 (neg2 b41) b27 b76 b73 (neg2 b25)

theorem d11889 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 5 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b3 : v 3 := u7x0 (d11882 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : ¬ v 19 := u7x0 (d11858 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b267 : v 267 := u9x0 (d11888 v h) (neg2 b37) b5 (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b59 : v 59 := u3x2 h.g50.c6987 (neg2 b328) (neg2 b199)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b35 : ¬ v 35 := u4x0 h.g8.c687 (neg2 b37) (neg2 b59) (neg2 b61)
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  exact u5x5 (d11883 v h) b35 b84 (neg2 b107) b81 (neg2 b232)

theorem d11890 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : ¬ v 19 := u7x0 (d11858 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b68 : v 68 := u8x0 (d11889 v h) b5 (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d11891 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 127 ∨ v 125 ∨ ¬ v 107 ∨ v 81 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b35 : v 35 := u5x0 (d11883 v h) b84 (neg2 b107) b81 (neg2 b232)
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b59 : v 59 := u3x2 h.g23.c3274 (neg2 b124) (neg2 b94)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  exact u4x4 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58) (neg2 b59)

theorem d11892 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 84 ∨ ¬ v 5 ∨ v 79 ∨ v 78 ∨ v 12 ∨ ¬ v 6 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : v 10 := u8x5 (d11854 v h) (neg2 b35) (neg2 b5) b79 b78 b12 (neg2 b6) (neg2 b40)
  exact u8x8 (d11867 v h) (neg2 b35) (neg2 b84) (neg2 b10) b79 b78 (neg2 b5) (neg2 b6) (neg2 b40)

theorem d11893 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 68 ∨ v 1 ∨ ¬ v 107 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  exact u4x4 (d8545 v h) b1 (neg2 b68) b114 b115

theorem d11895 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 5 ∨ v 27 ∨ v 12 ∨ v 197 ∨ v 161 ∨ v 125 ∨ ¬ v 107 ∨ ¬ v 40 ∨ v 81 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b35 : v 35 := u5x0 (d11883 v h) b84 (neg2 b107) b81 (neg2 b232)
  have b127 : ¬ v 127 := u6x1 (d11891 v h) b84 b125 (neg2 b107) b81 (neg2 b232)
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b10 : v 10 := u8x5 (d11854 v h) (neg2 b35) (neg2 b5) b79 b78 b12 (neg2 b6) (neg2 b40)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b77 : v 77 := u5x1 h.g11.c1194 b8 b78 b79 b16
  have b80 : v 80 := u5x4 h.g17.c2059 b36 b37 b78 b79
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d11896 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ v 114 ∨ v 78 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 74 ∨ v 113 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b77 : ¬ v 77 := u3x1 h.g26.c3495 (neg2 b159) b27
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b80 : v 80 := u4x3 h.g13.c1517 b77 b78 b79
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b76 : v 76 := u7x4 (d11318 v h) b74 b43 (neg2 b41) b27 b73 (neg2 b25)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b20 : v 20 := u3x2 h.g22.c3187 (neg2 b112) (neg2 b76)
  have b48 : v 48 := u5x4 h.g18.c2257 b43 b73 b74 b47
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  exact u5x5 h.g11.c1194 b8 b77 b78 b79 b16

theorem d11897 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 114 ∨ v 78 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 74 ∨ v 113 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b77 : ¬ v 77 := u3x1 h.g28.c3727 (neg2 b195) b27
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b80 : v 80 := u4x3 h.g13.c1517 b77 b78 b79
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b76 : v 76 := u7x4 (d11323 v h) b74 b51 (neg2 b49) b27 b73 (neg2 b25)
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b20 : v 20 := u3x2 h.g22.c3187 (neg2 b112) (neg2 b76)
  have b56 : v 56 := u5x4 h.g19.c2582 b51 b73 b74 b55
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b16 : ¬ v 16 := u4x1 h.g3.c315 (neg2 b3) (neg2 b49) (neg2 b56)
  exact u5x5 h.g11.c1194 b8 b77 b78 b79 b16

theorem d11898 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b74 : ¬ v 74 := u7x0 (d11836 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b19 : ¬ v 19 := u7x0 (d11858 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b3 : v 3 := u7x0 (d11882 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b5 : v 5 := u7x0 (d11890 v h) (neg2 b40) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b84 : v 84 := u11x0 (d11895 v h) (neg2 b5) b27 b12 b197 b161 b125 (neg2 b107) (neg2 b40) b81 (neg2 b232)
  have b35 : ¬ v 35 := u8x0 (d11892 v h) (neg2 b84) (neg2 b5) b79 b78 b12 (neg2 b6) (neg2 b40)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b159 : ¬ v 159 := u9x0 (d11896 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b195 : ¬ v 195 := u9x0 (d11897 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b76 : ¬ v 76 := u3x1 h.g24.c3286 (neg2 b126) b19
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b38 : ¬ v 38 := u4x2 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b39)
  have b62 : v 62 := u5x4 h.g42.c5641 b22 b38 b163 b199
  have b11 : v 11 := u6x0 (d11494 v h) b210 b174 b246 (neg2 b84) b38
  have b63 : ¬ v 63 := u4x3 h.g7.c614 (neg2 b30) (neg2 b31) (neg2 b62)
  have b59 : ¬ v 59 := u4x2 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b62)
  exact u5x5 h.g21.c2914 b59 b73 (neg2 b94) b63 b76

theorem d11899 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 84 ∨ v 163 ∨ v 199 ∨ v 210 ∨ v 174 ∨ v 246 ∨ v 22 ∨ ¬ v 31 ∨ v 76 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b62 : v 62 := u5x4 h.g42.c5641 b22 b38 b163 b199
  have b11 : v 11 := u6x0 (d11494 v h) b210 b174 b246 (neg2 b84) b38
  have b63 : ¬ v 63 := u4x3 h.g7.c614 (neg2 b30) (neg2 b31) (neg2 b62)
  have b59 : ¬ v 59 := u4x2 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b62)
  exact u5x5 h.g21.c2914 b59 b73 (neg2 b94) b63 b76

theorem d11900 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 199 ∨ v 125 ∨ v 210 ∨ v 174 ∨ v 246 ∨ v 22 ∨ v 74 ∨ v 76 ∨ v 124 ∨ v 79 ∨ v 27 ∨ ¬ v 6 ∨ v 12 ∨ v 40 ∨ v 81 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b84 : v 84 := u6x0 (d11891 v h) (neg2 b127) b125 (neg2 b107) b81 (neg2 b232)
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b80 : ¬ v 80 := u3x1 h.g24.c3287 (neg2 b126) b27
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b10 : v 10 := u5x1 h.g12.c1264 b8 b12 b79 b80
  have b38 : v 38 := u13x0 (d11899 v h) (neg2 b84) b163 b199 b210 b174 b246 b22 (neg2 b31) b76 (neg2 b30) b73 (neg2 b94)
  have b39 : ¬ v 39 := u4x3 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b38)
  have b35 : v 35 := u5x0 h.g16.c1930 b73 b74 b39 b76
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  exact u5x5 h.g17.c2061 b36 b37 b78 b79 b40

theorem d11901 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 35 ∨ v 80 ∨ v 79 ∨ v 78 ∨ ¬ v 6 ∨ v 12 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b10 : v 10 := u5x1 h.g12.c1264 b8 b12 b79 b80
  have b37 : v 37 := u5x1 h.g17.c2061 b36 b78 b79 b40
  exact u4x4 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35) (neg2 b37)

theorem d11902 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 80 ∨ ¬ v 162 ∨ ¬ v 163 ∨ v 199 ∨ v 210 ∨ v 174 ∨ v 246 ∨ v 23 ∨ v 22 ∨ ¬ v 31 ∨ v 74 ∨ v 76 ∨ v 79 ∨ v 78 ∨ ¬ v 6 ∨ v 12 ∨ v 40 ∨ ¬ v 30 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b35 : v 35 := u3x2 h.g26.c3520 (neg2 b162) (neg2 b84)
  have b5 : ¬ v 5 := u8x0 (d11901 v h) (neg2 b35) b80 b79 b78 (neg2 b6) b12 b40
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b38 : v 38 := u6x5 (d11494 v h) b11 b210 b174 b246 (neg2 b84)
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b39 : ¬ v 39 := u4x3 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b38)
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b46 : v 46 := u3x2 h.g30.c3836 (neg2 b211) (neg2 b88)
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b47 : ¬ v 47 := u4x3 h.g6.c558 (neg2 b30) (neg2 b31) (neg2 b46)
  exact u5x5 h.g43.c5982 b23 b39 b47 b199 b235

theorem d11903 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 161 ∨ v 125 ∨ v 210 ∨ v 174 ∨ v 246 ∨ v 138 ∨ v 23 ∨ v 22 ∨ v 159 ∨ v 74 ∨ v 76 ∨ v 124 ∨ v 79 ∨ v 27 ∨ ¬ v 6 ∨ v 12 ∨ v 40 ∨ v 81 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b163 : v 163 := u19x0 (d11900 v h) b199 b125 b210 b174 b246 b22 b74 b76 b124 b79 b27 (neg2 b6) b12 b40 b81 (neg2 b30) b73 (neg2 b232)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b84 : ¬ v 84 := u20x0 (d11902 v h) b80 (neg2 b162) (neg2 b163) b199 b210 b174 b246 b23 b22 (neg2 b31) b74 b76 b79 b78 (neg2 b6) b12 b40 (neg2 b30) (neg2 b94)
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b35 : v 35 := u5x0 (d11883 v h) b84 (neg2 b107) b81 (neg2 b232)
  have b127 : ¬ v 127 := u6x1 (d11891 v h) b84 b125 (neg2 b107) b81 (neg2 b232)
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b5 : ¬ v 5 := u8x0 (d11901 v h) (neg2 b35) b80 b79 b78 (neg2 b6) b12 b40
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b46 : v 46 := u3x2 h.g30.c3836 (neg2 b211) (neg2 b88)
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b47 : ¬ v 47 := u4x3 h.g6.c558 (neg2 b30) (neg2 b31) (neg2 b46)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d11904 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 80 ∨ ¬ v 198 ∨ v 74 ∨ v 114 ∨ v 79 ∨ v 78 ∨ ¬ v 6 ∨ v 12 ∨ ¬ v 3 ∨ v 40 ∨ v 113 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b51 : v 51 := u3x2 h.g26.c3521 (neg2 b162) (neg2 b92)
  have b43 : v 43 := u3x2 h.g29.c3753 (neg2 b198) (neg2 b88)
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b116 : ¬ v 116 := u3x0 h.g23.c3223 (neg2 b92) b49
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : v 35 := u5x0 h.g16.c1929 b73 b74 (neg2 b83) b40
  have b5 : ¬ v 5 := u8x0 (d11901 v h) (neg2 b35) b80 b79 b78 (neg2 b6) b12 b40
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  exact u7x7 (d8734 v h) b68 b49 (neg2 b51) b67 b66 b41 (neg2 b43)

theorem d11905 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 266 ∨ v 22 ∨ ¬ v 31 ∨ v 74 ∨ v 76 ∨ v 12 ∨ ¬ v 30 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  exact u4x4 h.g50.c6992 (neg2 b94) b326 b327 b328

theorem d11906 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 74 ∨ v 76 ∨ v 82 ∨ ¬ v 75 ∨ v 79 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 40 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b195 : ¬ v 195 := u9x0 (d11897 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b159 : ¬ v 159 := u9x0 (d11896 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b199 : v 199 := u22x0 (d11903 v h) b161 b125 b210 b174 b246 b138 b23 b22 b159 b74 b76 b124 b79 b27 (neg2 b6) b12 b40 b81 (neg2 b30) b73 (neg2 b232)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b80 : ¬ v 80 := u3x1 h.g29.c3751 (neg2 b198) b27
  have b162 : ¬ v 162 := u14x0 (d11904 v h) b80 (neg2 b198) b74 b114 b79 b78 (neg2 b6) b12 (neg2 b3) b40 b113 b73 (neg2 b232)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b5 : v 5 := u9x0 (d11905 v h) b266 b22 (neg2 b31) b74 b76 b12 (neg2 b30) (neg2 b94)
  have b35 : ¬ v 35 := u8x1 (d11901 v h) (neg2 b5) b80 b79 b78 (neg2 b6) b12 b40
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  exact u5x5 (d11883 v h) b35 b84 (neg2 b107) b81 (neg2 b232)

theorem d11907 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 74 ∨ v 76 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  exact u7x7 (d11310 v h) b74 b59 (neg2 b57) b27 b76 b73 (neg2 b25)

theorem d11908 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 74 ∨ v 76 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  exact u7x7 (d11323 v h) b74 b51 (neg2 b49) b27 b76 b73 (neg2 b25)

theorem d11909 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 76 ∨ v 82 ∨ ¬ v 75 ∨ v 79 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 40 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b17 : ¬ v 17 := u13x0 (d11906 v h) b74 b76 b82 (neg2 b75) b79 (neg2 b6) (neg2 b3) b40 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b41 : v 41 := u5x2 h.g34.c4283 b17 b33 b49 b57
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  exact u7x7 (d11318 v h) b74 b43 (neg2 b41) b27 b76 b73 (neg2 b25)

theorem d11910 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 57 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 70 ∨ v 114 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b41 : v 41 := u5x2 h.g34.c4283 b17 b33 b49 b57
  have b163 : v 163 := u5x2 h.g34.c4265 b17 b33 b49 b57
  have b153 : ¬ v 153 := u4x1 (d8010 v h) b57 b49 b17
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b180 : v 180 := u2x1 h.g51.c7067 (neg2 b338)
  have b262 : ¬ v 262 := u3x0 h.g45.c6444 (neg2 b180) b14
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b144 : ¬ v 144 := u3x1 h.g45.c6436 (neg2 b261) b14
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b5 : ¬ v 5 := u9x1 (d11822 v h) (neg2 b2) (neg2 b21) (neg2 b15) (neg2 b19) (neg2 b74) b71 b105 (neg2 b94)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  exact u5x5 h.g15.c1818 b33 b37 b66 b67 b40

theorem d11911 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 43 ∨ ¬ v 55 ∨ ¬ v 49 ∨ v 76 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d11912 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 350 ∨ ¬ v 55 ∨ ¬ v 49 ∨ v 57 ∨ ¬ v 116 ∨ v 17 ∨ v 76 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b86 : ¬ v 86 := u3x1 h.g31.c3969 (neg2 b232) b43
  have b41 : ¬ v 41 := u8x0 (d11911 v h) b43 (neg2 b55) (neg2 b49) b76 (neg2 b30) b73 (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  exact u4x4 h.g53.c7174 (neg2 b87) b348 b349 b350

theorem d11913 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 47 ∨ ¬ v 349 ∨ v 41 ∨ ¬ v 43 ∨ v 326 ∨ v 17 ∨ ¬ v 19 ∨ ¬ v 74 ∨ v 114 ∨ ¬ v 75 ∨ v 12 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b349 : v 349 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b212 : ¬ v 212 := u3x1 h.g52.c7164 (neg2 b349) b46
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  have b262 : ¬ v 262 := u3x0 h.g45.c6443 (neg2 b176) b12
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b45 : v 45 := u5x1 h.g17.c2165 b41 b46 b47 b68
  exact u4x4 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d11914 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 339 ∨ v 247 ∨ v 245 ∨ v 309 ∨ v 265 ∨ ¬ v 74 ∨ ¬ v 75 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b212 : ¬ v 212 := u3x1 h.g51.c7081 (neg2 b339) b22
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  exact u5x5 h.g49.c6859 (neg2 b74) b309 b310 b311 b312

theorem d11915 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 22 ∨ ¬ v 216 ∨ ¬ v 199 ∨ v 41 ∨ ¬ v 43 ∨ v 54 ∨ v 382 ∨ v 354 ∨ v 326 ∨ v 93 ∨ v 17 ∨ ¬ v 19 ∨ ¬ v 74 ∨ v 114 ∨ ¬ v 75 ∨ v 27 ∨ ¬ v 6 ∨ v 12 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b349 : v 349 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b46 : ¬ v 46 := u4x3 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b212 : ¬ v 212 := u3x1 h.g52.c7164 (neg2 b349) b46
  have b47 : v 47 := u13x1 (d11913 v h) b46 (neg2 b349) b41 (neg2 b43) b326 b17 (neg2 b19) (neg2 b74) b114 (neg2 b75) b12 (neg2 b94)
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b23 : ¬ v 23 := u4x1 h.g5.c437 (neg2 b19) (neg2 b43) (neg2 b47)
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b267 : ¬ v 267 := u3x0 h.g45.c6485 (neg2 b216) b23
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b262 : ¬ v 262 := u3x0 h.g45.c6443 (neg2 b176) b12
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b59 : v 59 := u7x6 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b93
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b38 : v 38 := u5x1 h.g42.c5584 b12 b46 b54 b62
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b8 : v 8 := u3x2 h.g45.c6433 (neg2 b261) (neg2 b132)
  have b35 : ¬ v 35 := u4x2 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b38)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  exact u3x3 (d8738 v h) b35 b5 (neg2 b19)

theorem d11916 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 70 ∨ v 114 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b49 : v 49 := u14x0 (d11910 v h) b57 (neg2 b74) b76 (neg2 b70) b114 (neg2 b75) (neg2 b6) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b55 : v 55 := u5x3 h.g19.c2598 b51 b73 b54 b76
  have b14 : ¬ v 14 := u4x1 h.g3.c314 (neg2 b3) (neg2 b49) (neg2 b55)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b350 : ¬ v 350 := u2x0 h.g52.c7166 b252
  have b43 : v 43 := u12x0 (d11912 v h) b350 (neg2 b55) (neg2 b49) b57 (neg2 b116) b17 b76 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b22 : v 22 := u9x0 (d11914 v h) (neg2 b339) b247 b245 b309 b265 (neg2 b74) (neg2 b75) b12
  have b349 : ¬ v 349 := u20x0 (d11915 v h) (neg2 b22) (neg2 b216) (neg2 b199) b41 (neg2 b43) b54 b382 b354 b326 b93 b17 (neg2 b19) (neg2 b74) b114 (neg2 b75) b27 (neg2 b6) b12 (neg2 b94)
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b59 : v 59 := u3x2 h.g50.c6987 (neg2 b328) (neg2 b199)
  have b63 : v 63 := u3x2 h.g50.c6990 (neg2 b328) (neg2 b216)
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c493 (neg2 b19) (neg2 b59) (neg2 b63)
  have b356 : ¬ v 356 := u3x0 h.g53.c7222 (neg2 b212) b62
  have b311 : ¬ v 311 := u3x0 h.g49.c6849 (neg2 b216) b23
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b248 : v 248 := u2x1 h.g49.c6851 (neg2 b312)
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d11917 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 212 ∨ v 310 ∨ ¬ v 87 ∨ v 348 ∨ ¬ v 43 ∨ v 23 ∨ v 309 ∨ ¬ v 19 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b22 : v 22 := u3x2 h.g51.c7081 (neg2 b339) (neg2 b212)
  have b311 : ¬ v 311 := u3x0 h.g49.c6849 (neg2 b216) b23
  have b46 : ¬ v 46 := u4x3 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43)
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b349 : ¬ v 349 := u3x0 h.g52.c7164 (neg2 b212) b46
  have b248 : v 248 := u2x1 h.g49.c6851 (neg2 b312)
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  exact u3x3 h.g52.c7172 (neg2 b350) (neg2 b248) b46

theorem d11918 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 212 ∨ ¬ v 43 ∨ ¬ v 18 ∨ v 62 ∨ ¬ v 19 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : ¬ v 46 := u4x3 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43)
  have b122 : v 122 := u5x1 h.g41.c5527 b12 b46 (neg2 b212) b62
  have b38 : v 38 := u5x1 h.g42.c5581 b12 b46 (neg2 b212) b62
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b35 : ¬ v 35 := u4x2 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b38)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  exact u3x3 (d8738 v h) b35 b5 (neg2 b19)

theorem d11919 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 22 ∨ ¬ v 212 ∨ ¬ v 18 ∨ v 62 ∨ ¬ v 19 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : v 127 := u5x1 h.g42.c5608 b22 b46 (neg2 b212) b62
  have b122 : v 122 := u5x1 h.g41.c5527 b12 b46 (neg2 b212) b62
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d11920 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 107 ∨ ¬ v 84 ∨ v 223 ∨ ¬ v 74 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 33 ∨ v 105 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b24 : ¬ v 24 := u4x3 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b21 : v 21 := u7x1 (d11824 v h) (neg2 b102) b24 (neg2 b3) (neg2 b74) b105 (neg2 b232)
  have b61 : v 61 := u15x6 (d11834 v h) b2 (neg2 b84) b186 b150 b222 (neg2 b3) (neg2 b21) b223 (neg2 b107) (neg2 b6) (neg2 b18) (neg2 b102) (neg2 b19) b33
  exact u4x4 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58) (neg2 b61)

theorem d11921 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 310 ∨ v 338 ∨ ¬ v 43 ∨ v 23 ∨ ¬ v 107 ∨ v 160 ∨ v 62 ∨ ¬ v 116 ∨ ¬ v 74 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 12 ∨ ¬ v 3 ∨ v 40 ∨ v 33 ∨ v 105 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b339 : ¬ v 339 := u10x0 (d11917 v h) (neg2 b212) b310 (neg2 b87) b348 (neg2 b43) b23 b309 (neg2 b19) (neg2 b74)
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b252 : v 252 := u2x1 h.g51.c7083 (neg2 b340)
  have b225 : ¬ v 225 := u3x1 h.g51.c7084 (neg2 b340) b17
  have b312 : ¬ v 312 := u3x0 h.g49.c6857 (neg2 b252) b23
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b189 : ¬ v 189 := u3x1 h.g49.c6844 (neg2 b311) b17
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b22 : ¬ v 22 := u7x0 (d11918 v h) (neg2 b212) (neg2 b43) (neg2 b18) b62 (neg2 b19) b12
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b5 : ¬ v 5 := u11x0 (d11920 v h) (neg2 b15) (neg2 b107) (neg2 b84) b223 (neg2 b74) (neg2 b6) (neg2 b3) b33 b105 (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b34 : ¬ v 34 := u4x1 (d10305 v h) (neg2 b19) b5 (neg2 b18)
  have b68 : v 68 := u8x5 (d7778 v h) b67 b66 (neg2 b74) b41 b17 (neg2 b43) (neg2 b19)
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b1 : v 1 := u3x2 h.g23.c3218 (neg2 b116) (neg2 b68)
  exact u2x2 (d9839 v h) (neg2 b2) (neg2 b1)

theorem d11922 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ v 338 ∨ ¬ v 43 ∨ v 23 ∨ ¬ v 107 ∨ v 160 ∨ v 62 ∨ ¬ v 74 ∨ v 114 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 40 ∨ v 33 ∨ ¬ v 30 ∨ v 105 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b176 : ¬ v 176 := fun z => rejected (Or.inl z)
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b212 : ¬ v 212 := u18x0 (d11921 v h) b310 b338 (neg2 b43) b23 (neg2 b107) b160 b62 (neg2 b116) (neg2 b74) (neg2 b75) (neg2 b6) b12 (neg2 b3) b40 b33 b105 (neg2 b232)
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b326 : v 326 := u4x1 h.g50.c6992 (neg2 b94) b327 b328
  have b225 : ¬ v 225 := u3x1 h.g49.c6852 (neg2 b312) b17
  have b252 : ¬ v 252 := u3x1 h.g49.c6857 (neg2 b312) b23
  have b140 : v 140 := u2x1 h.g50.c6968 (neg2 b326)
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b350 : ¬ v 350 := u2x0 h.g52.c7166 b252
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b1 : ¬ v 1 := u4x0 h.g0.c61 (neg2 b11) (neg2 b25) (neg2 b30)
  have b189 : ¬ v 189 := u3x1 h.g51.c7076 (neg2 b339) b17
  have b194 : ¬ v 194 := u3x1 h.g52.c7160 (neg2 b349) b42
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b46 : v 46 := u5x2 h.g41.c5551 b12 (neg2 b140) b194 b62
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b5 : ¬ v 5 := u11x0 (d11920 v h) (neg2 b15) (neg2 b107) (neg2 b84) b223 (neg2 b74) (neg2 b6) (neg2 b3) b33 b105 (neg2 b232)
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  exact u5x5 h.g17.c2146 b41 b45 b66 (neg2 b87) b48

theorem d11923 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 23 ∨ v 178 ∨ v 62 ∨ v 59 ∨ ¬ v 74 ∨ v 114 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 40 ∨ v 33 ∨ ¬ v 30 ∨ v 105 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b160 : ¬ v 160 := u3x0 h.g26.c3506 (neg2 b94) b59
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b176 : v 176 := u18x0 (d11922 v h) b338 (neg2 b43) b23 (neg2 b107) b160 b62 (neg2 b74) b114 (neg2 b75) (neg2 b6) (neg2 b3) b40 b33 (neg2 b30) b105 (neg2 b25) (neg2 b232)
  have b262 : ¬ v 262 := u3x0 h.g45.c6443 (neg2 b176) b12
  have b22 : v 22 := u4x1 (d11793 v h) (neg2 b176) b265 b12
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b212 : ¬ v 212 := u7x1 (d11918 v h) (neg2 b22) (neg2 b43) (neg2 b18) b62 (neg2 b19) b12
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  exact u3x3 h.g50.c6979 (neg2 b327) (neg2 b163) b59

theorem d11924 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ v 328 ∨ v 59 ∨ v 265 ∨ v 12 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  exact u3x3 h.g50.c6979 (neg2 b327) (neg2 b163) b59

theorem d11926 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 87 ∨ v 86 ∨ ¬ v 116 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d11927 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 70 ∨ v 82 ∨ ¬ v 75 ∨ v 79 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b74 : v 74 := u12x0 (d11909 v h) b76 b82 (neg2 b75) b79 (neg2 b6) (neg2 b3) b40 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b57 : v 57 := u13x0 (d11916 v h) (neg2 b74) b76 (neg2 b70) b114 (neg2 b75) (neg2 b6) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b43 : ¬ v 43 := u16x0 (d11923 v h) b23 b178 b62 b59 (neg2 b74) b114 (neg2 b75) (neg2 b6) (neg2 b3) b40 b33 (neg2 b30) b105 (neg2 b25) (neg2 b232)
  have b86 : ¬ v 86 := u3x1 h.g31.c3969 (neg2 b232) b43
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b41 : v 41 := u4x0 (d11926 v h) b87 b86 (neg2 b116)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b47 : ¬ v 47 := u4x1 h.g8.c734 (neg2 b41) (neg2 b57) (neg2 b63)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d11928 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 82 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 81 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b159 : ¬ v 159 := u9x0 (d11896 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b195 : ¬ v 195 := u9x0 (d11897 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d11929 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 75 ∨ v 79 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b76 : ¬ v 76 := u9x0 (d11928 v h) b82 (neg2 b75) (neg2 b6) (neg2 b3) b81 b73 (neg2 b25) (neg2 b232)
  have b74 : v 74 := u12x0 (d11909 v h) b76 b82 (neg2 b75) b79 (neg2 b6) (neg2 b3) b40 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b70 : ¬ v 70 := u12x1 (d11927 v h) b76 b82 (neg2 b75) b79 (neg2 b6) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b8 : v 8 := u3x2 h.g22.c3162 (neg2 b109) (neg2 b69)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b67 : v 67 := u5x3 h.g20.c2800 b57 b61 (neg2 b94) b68
  exact u4x4 (d7892 v h) b76 (neg2 b67) b11 b5

theorem d11930 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 75 ∨ v 111 ∨ v 110 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 113 ∨ ¬ v 30 ∨ v 105 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b102 : ¬ v 102 := u3x2 (d11765 v h) (neg2 b106) (neg2 b232)
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b76 : ¬ v 76 := u5x4 (d11505 v h) b17 (neg2 b75) b113 (neg2 b74)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b8 : v 8 := u3x2 h.g22.c3162 (neg2 b109) (neg2 b69)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u4x1 (d7892 v h) b76 b11 b5
  exact u7x7 (d8426 v h) b68 b57 b66 b17 b67 (neg2 b59) (neg2 b19)

theorem d11931 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 34 ∨ ¬ v 102 ∨ ¬ v 35 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b34) (neg2 b35)

theorem d11932 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 114 ∨ v 74 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 33 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b41 : v 41 := u5x2 h.g34.c4283 b17 b33 b49 b57
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  exact u7x7 (d11318 v h) b74 b43 (neg2 b41) b27 b76 b73 (neg2 b25)

theorem d11933 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 197 ∨ v 161 ∨ v 125 ∨ v 210 ∨ v 174 ∨ v 138 ∨ ¬ v 17 ∨ v 195 ∨ v 159 ∨ v 74 ∨ v 246 ∨ v 59 ∨ v 196 ∨ ¬ v 35 ∨ v 79 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 40 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b124 : ¬ v 124 := u3x0 h.g23.c3274 (neg2 b94) b59
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b199 : v 199 := u22x0 (d11903 v h) b161 b125 b210 b174 b246 b138 b23 b22 b159 b74 b76 b124 b79 b27 (neg2 b6) b12 b40 b81 (neg2 b30) b73 (neg2 b232)
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b80 : ¬ v 80 := u3x1 h.g29.c3751 (neg2 b198) b27
  have b5 : v 5 := u9x0 (d11905 v h) b266 b22 (neg2 b31) b74 b76 b12 (neg2 b30) (neg2 b94)
  exact u8x8 (d11901 v h) (neg2 b5) (neg2 b35) b80 b79 b78 (neg2 b6) b12 b40

theorem d11934 (v : Nat → Prop) (h : Inputs v) : v 114 ∨ v 74 ∨ v 59 ∨ ¬ v 35 ∨ ¬ v 75 ∨ v 79 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 40 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : ¬ v 114 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : v 107 := u10x0 (d11930 v h) (neg2 b75) b111 b110 (neg2 b6) (neg2 b3) b113 (neg2 b30) b105 (neg2 b232)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b124 : ¬ v 124 := u3x0 h.g23.c3274 (neg2 b94) b59
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b159 : ¬ v 159 := u9x0 (d11896 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b195 : ¬ v 195 := u9x0 (d11897 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b17 : v 17 := u9x0 (d11932 v h) b114 b74 (neg2 b75) (neg2 b6) (neg2 b3) b33 b73 (neg2 b25)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b76 : v 76 := u23x0 (d11933 v h) b197 b161 b125 b210 b174 b138 (neg2 b17) b195 b159 b74 b246 b59 b196 (neg2 b35) b79 (neg2 b6) (neg2 b3) b40 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d11935 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 76 ∨ ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 75 ∨ v 12 ∨ v 137 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b69 : v 69 := u5x1 h.g12.c1377 b18 b22 (neg2 b75) (neg2 b76)
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b173 : ¬ v 173 := u3x0 h.g27.c3584 (neg2 b69) b12
  exact u8x8 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245 (neg2 b76)

theorem d11936 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 265 ∨ ¬ v 76 ∨ ¬ v 34 ∨ v 160 ∨ ¬ v 35 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 12 ∨ ¬ v 3 ∨ v 71 ∨ v 137 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b209 : v 209 := u4x1 h.g30.c3838 (neg2 b212) b210 b211
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b89 : v 89 := u2x1 h.g29.c3814 (neg2 b209)
  have b69 : ¬ v 69 := u3x1 h.g29.c3816 (neg2 b209) b12
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b18 : v 18 := u5x0 h.g12.c1374 b69 b22 b71 (neg2 b76)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b34) (neg2 b35)
  have b159 : ¬ v 159 := u3x0 h.g26.c3497 (neg2 b89) b51
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d11937 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 18 ∨ ¬ v 22 ∨ v 17 ∨ ¬ v 76 ∨ v 62 ∨ ¬ v 114 ∨ ¬ v 34 ∨ ¬ v 58 ∨ v 186 ∨ ¬ v 75 ∨ v 12 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b89 : v 89 := u2x1 h.g29.c3814 (neg2 b209)
  have b11 : v 11 := u2x1 (d7956 v h) (neg2 b209)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b1 : ¬ v 1 := u4x0 h.g0.c61 (neg2 b11) (neg2 b25) (neg2 b30)
  have b2 : ¬ v 2 := u4x0 h.g0.c39 (neg2 b11) (neg2 b18) (neg2 b22)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b66 : ¬ v 66 := u3x1 h.g23.c3202 (neg2 b114) b1
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b46 : v 46 := u5x2 h.g41.c5530 b12 b122 b54 b62
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b45 : ¬ v 45 := u4x2 h.g5.c443 (neg2 b21) (neg2 b22) (neg2 b46)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b9 : ¬ v 9 := u4x0 h.g0.c51 (neg2 b11) (neg2 b21) (neg2 b22)
  exact u5x5 h.g40.c5172 b9 b37 b45 b189 b61

theorem d11939 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 198 ∨ v 197 ∨ ¬ v 18 ∨ ¬ v 22 ∨ v 17 ∨ ¬ v 76 ∨ ¬ v 114 ∨ v 223 ∨ ¬ v 34 ∨ ¬ v 58 ∨ v 196 ∨ v 222 ∨ v 186 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b38 : ¬ v 38 := u4x3 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b34)
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b66 : ¬ v 66 := u3x1 h.g23.c3202 (neg2 b114) b1
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b9 : ¬ v 9 := u4x0 h.g0.c51 (neg2 b11) (neg2 b21) (neg2 b22)
  exact u5x5 h.g39.c5154 b9 b37 b153 b189 b61

theorem d11940 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 138 ∨ ¬ v 22 ∨ ¬ v 76 ∨ ¬ v 57 ∨ ¬ v 114 ∨ ¬ v 34 ∨ ¬ v 58 ∨ v 196 ∨ ¬ v 107 ∨ ¬ v 35 ∨ v 222 ∨ v 186 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 71 ∨ v 137 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b17 : ¬ v 17 := u9x0 (d11935 v h) (neg2 b76) (neg2 b57) (neg2 b58) (neg2 b75) b12 b137 (neg2 b30) (neg2 b25)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b34) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b34)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b209 : ¬ v 209 := u14x0 (d11937 v h) (neg2 b18) (neg2 b22) b17 (neg2 b76) b62 (neg2 b114) (neg2 b34) (neg2 b58) b186 (neg2 b75) b12 (neg2 b30) (neg2 b25)
  have b89 : v 89 := u15x0 (d11939 v h) b198 b197 (neg2 b18) (neg2 b22) b17 (neg2 b76) (neg2 b114) b223 (neg2 b34) (neg2 b58) b196 b222 b186 (neg2 b75)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b50 : ¬ v 50 := u4x1 h.g9.c757 (neg2 b49) (neg2 b57) (neg2 b58)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b176 : ¬ v 176 := u5x2 h.g42.c5575 b12 b38 b54 b62
  have b245 : ¬ v 245 := u3x0 h.g32.c4053 (neg2 b89) b54
  have b72 : v 72 := u5x4 h.g19.c2538 b50 (neg2 b89) b54 b71
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d11941 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 265 ∨ ¬ v 76 ∨ v 62 ∨ v 119 ∨ v 155 ∨ ¬ v 75 ∨ v 12 ∨ v 118 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d11942 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 79 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b82 : v 82 := u10x0 (d11929 v h) (neg2 b75) b79 (neg2 b6) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b186 : ¬ v 186 := u3x0 h.g28.c3670 (neg2 b82) b33
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b35 : v 35 := u3x2 h.g31.c3968 (neg2 b232) (neg2 b82)
  have b107 : v 107 := u10x0 (d11930 v h) (neg2 b75) b111 b110 (neg2 b6) (neg2 b3) b113 (neg2 b30) b105 (neg2 b232)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b59 : ¬ v 59 := u4x3 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b74 : ¬ v 74 := u5x0 (d11931 v h) (neg2 b34) (neg2 b102) (neg2 b35) (neg2 b232)
  have b114 : v 114 := u13x0 (d11934 v h) b74 b59 (neg2 b35) (neg2 b75) b79 (neg2 b6) (neg2 b3) b40 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b57 : v 57 := u3x2 h.g23.c3208 (neg2 b114) (neg2 b94)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b76 : v 76 := u7x4 (d11310 v h) b74 b59 (neg2 b57) b27 b73 (neg2 b25)
  have b17 : ¬ v 17 := u9x0 (d11935 v h) (neg2 b76) (neg2 b57) (neg2 b58) (neg2 b75) b12 b137 (neg2 b30) (neg2 b25)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b22 : v 22 := u13x0 (d11936 v h) b265 (neg2 b76) (neg2 b34) b160 (neg2 b35) (neg2 b75) (neg2 b6) b12 (neg2 b3) b71 b137 (neg2 b94)
  have b18 : v 18 := u11x0 (d11941 v h) b265 (neg2 b76) b62 b119 b155 (neg2 b75) b12 b118 (neg2 b30) (neg2 b25)
  have b138 : v 138 := u20x1 (d11940 v h) (neg2 b18) (neg2 b22) (neg2 b76) (neg2 b57) (neg2 b114) (neg2 b34) (neg2 b58) b196 (neg2 b107) (neg2 b35) b222 b186 (neg2 b75) (neg2 b6) (neg2 b3) b71 b137 (neg2 b30) (neg2 b25)
  have b83 : v 83 := u2x1 h.g24.c3358 (neg2 b138)
  have b37 : v 37 := u5x1 h.g15.c1830 b33 (neg2 b82) (neg2 b83) b40
  have b21 : ¬ v 21 := u4x1 h.g4.c402 (neg2 b18) (neg2 b34) (neg2 b37)
  have b66 : v 66 := u5x2 h.g12.c1332 b17 b21 (neg2 b75) (neg2 b76)
  have b1 : v 1 := u3x2 h.g23.c3202 (neg2 b114) (neg2 b66)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  exact u2x2 (d9839 v h) (neg2 b2) (neg2 b1)

theorem d11943 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b75 : ¬ v 75 := u9x0 (d11942 v h) b79 (neg2 b6) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b102 : ¬ v 102 := u3x2 (d11765 v h) (neg2 b106) (neg2 b232)
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b8 : v 8 := u3x2 h.g22.c3162 (neg2 b109) (neg2 b69)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b76 : v 76 := u5x4 h.g9.c885 b5 b73 b11 b75
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b67 : v 67 := u7x4 (d8426 v h) b68 b57 b66 b17 (neg2 b59) (neg2 b19)
  exact u3x3 h.g23.c3210 (neg2 b115) (neg2 b67) b1

theorem d11944 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 221 ∨ ¬ v 2 ∨ v 150 ∨ v 186 ∨ v 17 ∨ ¬ v 74 ∨ v 40 ∨ v 71 ∨ v 33 ∨ v 105 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b5 : ¬ v 5 := u9x1 (d11822 v h) (neg2 b2) (neg2 b21) (neg2 b15) (neg2 b19) (neg2 b74) b71 b105 (neg2 b94)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  exact u5x5 h.g15.c1821 b33 b37 b66 (neg2 b83) b40

theorem d11945 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 35 ∨ v 66 ∨ v 1 ∨ v 17 ∨ v 57 ∨ ¬ v 19 ∨ ¬ v 59 ∨ v 40 ∨ v 33 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b37 : v 37 := u5x1 h.g15.c1821 b33 b66 (neg2 b83) b40
  have b61 : ¬ v 61 := u4x3 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59)
  have b21 : ¬ v 21 := u4x1 h.g4.c407 (neg2 b19) (neg2 b35) (neg2 b37)
  have b64 : v 64 := u5x4 h.g20.c2802 b57 b61 (neg2 b94) b67
  have b24 : v 24 := u5x4 h.g12.c1330 b17 b21 b66 b67
  exact u4x4 h.g5.c494 (neg2 b19) (neg2 b24) (neg2 b59) (neg2 b64)

theorem d11946 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 68 ∨ ¬ v 35 ∨ v 66 ∨ v 57 ∨ ¬ v 19 ∨ ¬ v 59 ∨ v 40 ∨ v 33 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b39 : ¬ v 39 := u4x3 h.g4.c409 (neg2 b19) (neg2 b23) (neg2 b35)
  have b61 : v 61 := u5x1 h.g20.c2806 b57 (neg2 b94) b63 b68
  have b37 : v 37 := u5x1 h.g15.c1824 b33 b66 b39 b40
  exact u4x4 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59) (neg2 b61)

theorem d11947 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 66 ∨ v 1 ∨ v 17 ∨ v 57 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 40 ∨ v 33 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b115 : ¬ v 115 := u11x0 (d11945 v h) (neg2 b35) b66 b1 b17 b57 (neg2 b19) (neg2 b59) b40 b33 (neg2 b94)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b23 : ¬ v 23 := u10x0 (d11946 v h) b68 (neg2 b35) b66 b57 (neg2 b19) (neg2 b59) b40 b33 (neg2 b94)
  have b21 : v 21 := u5x1 h.g12.c1343 b17 (neg2 b74) b23 b68
  have b63 : v 63 := u8x4 (d8232 v h) b68 b17 b57 b23 b66 (neg2 b59) (neg2 b19)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b39 : ¬ v 39 := u4x1 h.g8.c689 (neg2 b35) (neg2 b59) (neg2 b63)
  exact u5x5 h.g15.c1824 b33 b37 b66 b39 b40

theorem d11948 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 19 ∨ ¬ v 74 ∨ v 71 ∨ v 105 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b21 : ¬ v 21 := u9x2 (d11822 v h) (neg2 b2) (neg2 b5) (neg2 b15) (neg2 b19) (neg2 b74) b71 b105 (neg2 b94)
  have b24 : ¬ v 24 := u4x3 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19)
  exact u5x5 h.g12.c1420 b18 b21 (neg2 b74) b71 b24

theorem d11949 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 211 ∨ v 76 ∨ v 209 ∨ v 17 ∨ v 57 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b49 : v 49 := u5x3 h.g34.c4274 b17 b33 (neg2 b153) b57
  have b327 : ¬ v 327 := u3x0 h.g50.c6977 (neg2 b153) b57
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b91 : ¬ v 91 := u5x3 h.g19.c2595 b51 b73 b54 b76
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  exact u4x4 h.g30.c3838 (neg2 b212) b209 b210 b211

theorem d11950 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 15 ∨ v 58 ∨ v 18 ∨ v 76 ∨ v 1 ∨ v 209 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 74 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b72 : v 72 := u5x4 h.g12.c1418 b18 b21 (neg2 b74) b71
  have b24 : v 24 := u5x4 h.g12.c1420 b18 b21 (neg2 b74) b71
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b64 : ¬ v 64 := u4x3 h.g5.c494 (neg2 b19) (neg2 b24) (neg2 b59)
  have b61 : v 61 := u5x1 h.g20.c2883 b58 (neg2 b94) b71 b64
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b153 : ¬ v 153 := u13x0 (d11949 v h) b211 b76 b209 b17 b57 (neg2 b6) (neg2 b3) b33 (neg2 b30) b73 (neg2 b25) (neg2 b94)
  have b189 : v 189 := u5x3 h.g44.c6129 b15 b40 b153 b64
  have b220 : ¬ v 220 := u5x3 h.g44.c6132 b15 b40 b153 b64
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b276 : v 276 := u4x1 (d7787 v h) b1 (neg2 b189) b274
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b256 : ¬ v 256 := u3x1 h.g46.c6560 (neg2 b276) b15
  have b184 : ¬ v 184 := u3x1 h.g50.c6983 (neg2 b327) b64
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

end Cached8101.EightSquare
