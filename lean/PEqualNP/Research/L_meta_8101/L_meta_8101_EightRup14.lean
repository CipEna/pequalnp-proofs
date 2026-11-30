import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup13

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d11951 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 76 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 74 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b35 : ¬ v 35 := u11x0 (d11947 v h) b66 b1 b17 b57 (neg2 b19) (neg2 b59) (neg2 b74) b40 b33 (neg2 b94)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b217 : ¬ v 217 := u4x0 (d10790 v h) (neg2 b6) (neg2 b69) (neg2 b5)
  have b15 : ¬ v 15 := u8x0 (d11948 v h) (neg2 b5) (neg2 b2) (neg2 b19) (neg2 b74) b71 b105 (neg2 b94)
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b21 : v 21 := u19x0 (d11950 v h) b15 b58 b18 b76 b1 b209 (neg2 b19) (neg2 b59) (neg2 b74) (neg2 b6) (neg2 b3) b40 b71 b33 (neg2 b30) b73 (neg2 b25) (neg2 b94)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b64 : v 64 := u5x4 h.g20.c2883 b58 b61 (neg2 b94) b71
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b68 : v 68 := u7x0 (d8426 v h) b57 b66 b17 b67 (neg2 b59) (neg2 b19)
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b255 : ¬ v 255 := u3x0 h.g33.c4117 (neg2 b83) b40
  have b183 : ¬ v 183 := u3x0 h.g27.c3653 (neg2 b83) b40
  have b219 : ¬ v 219 := u3x0 h.g30.c3885 (neg2 b83) b40
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d11952 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 3 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : v 79 := u8x0 (d11943 v h) (neg2 b6) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b102 : ¬ v 102 := u3x2 (d11765 v h) (neg2 b106) (neg2 b232)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b186 : ¬ v 186 := u3x0 h.g28.c3672 (neg2 b94) b57
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b150 : ¬ v 150 := u3x0 h.g25.c3440 (neg2 b94) b57
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b76 : ¬ v 76 := u12x0 (d11944 v h) b221 (neg2 b2) b150 b186 b17 (neg2 b74) b40 b71 b33 b105 (neg2 b232)
  have b66 : v 66 := u16x0 (d11951 v h) b76 (neg2 b2) (neg2 b69) (neg2 b19) (neg2 b59) (neg2 b74) (neg2 b6) (neg2 b3) b40 b71 b33 (neg2 b30) b73 (neg2 b25) (neg2 b94)
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b15 : ¬ v 15 := u8x0 (d11948 v h) (neg2 b5) (neg2 b2) (neg2 b19) (neg2 b74) b71 b105 (neg2 b94)
  have b21 : v 21 := u19x0 (d11950 v h) b15 b58 b18 b76 b1 b209 (neg2 b19) (neg2 b59) (neg2 b74) (neg2 b6) (neg2 b3) b40 b71 b33 (neg2 b30) b73 (neg2 b25) (neg2 b94)
  have b182 : ¬ v 182 := u3x0 h.g27.c3641 (neg2 b66) b15
  have b254 : ¬ v 254 := u3x0 h.g33.c4105 (neg2 b66) b15
  have b218 : ¬ v 218 := u3x0 h.g30.c3873 (neg2 b66) b15
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b68 : v 68 := u5x4 h.g20.c2800 b57 b61 (neg2 b94) b67
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b255 : ¬ v 255 := u3x0 h.g33.c4117 (neg2 b83) b40
  have b183 : ¬ v 183 := u3x0 h.g27.c3653 (neg2 b83) b40
  have b219 : ¬ v 219 := u3x0 h.g30.c3885 (neg2 b83) b40
  exact u6x6 (d8288 v h) b15 b255 b219 b183 b253 (neg2 b66)

theorem d11953 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 15 ∨ v 6 ∨ v 12 ∨ v 40 ∨ v 71 ∨ v 33 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b76 : ¬ v 76 := u12x0 (d11944 v h) b221 (neg2 b2) b150 b186 b17 (neg2 b74) b40 b71 b33 b105 (neg2 b232)
  have b75 : v 75 := u5x3 h.g10.c1129 b6 b73 b12 b76
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d11954 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 328 ∨ ¬ v 17 ∨ v 15 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 70 ∨ v 12 ∨ v 40 ∨ v 71 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b328 : v 328 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b189 : ¬ v 189 := u3x1 h.g50.c6985 (neg2 b328) b57
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b24 : v 24 := u4x0 (d10805 v h) (neg2 b74) (neg2 b75) b15
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b64 : ¬ v 64 := u4x3 h.g5.c494 (neg2 b19) (neg2 b24) (neg2 b59)
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b220 : ¬ v 220 := u3x1 h.g50.c6991 (neg2 b328) b64
  have b184 : ¬ v 184 := u5x2 h.g44.c6138 b15 b40 b189 b64
  have b153 : v 153 := u5x2 h.g44.c6129 b15 b40 b189 b64
  have b48 : v 48 := u5x2 h.g44.c6147 b15 b40 b189 b64
  have b72 : ¬ v 72 := u3x1 h.g30.c3832 (neg2 b211) b12
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b276 : ¬ v 276 := u3x0 h.g46.c6560 (neg2 b256) b15
  have b275 : v 275 := u4x3 (d8590 v h) b1 (neg2 b153) b276
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b61 : v 61 := u3x2 h.g50.c6989 (neg2 b328) (neg2 b208)
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b29 : v 29 := u5x1 h.g14.c1655 b26 b70 b71 b32
  have b18 : v 18 := u5x0 h.g12.c1418 b21 (neg2 b74) b71 b72
  have b62 : ¬ v 62 := u4x3 h.g7.c611 (neg2 b29) (neg2 b30) (neg2 b61)
  have b46 : v 46 := u7x0 (d11919 v h) b22 (neg2 b212) (neg2 b18) b62 (neg2 b19) b12
  have b42 : ¬ v 42 := u4x2 h.g5.c433 (neg2 b18) (neg2 b24) (neg2 b48)
  have b45 : ¬ v 45 := u4x2 h.g6.c555 (neg2 b29) (neg2 b30) (neg2 b46)
  exact u5x5 h.g17.c2222 b42 b45 b70 b71 b72

theorem d11955 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 3 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : ¬ v 6 := u7x0 (d11952 v h) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b17 : v 17 := u9x0 (d11953 v h) b15 b6 b12 b40 b71 b33 b73 (neg2 b232)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b75 : ¬ v 75 := u13x0 (d11954 v h) (neg2 b328) (neg2 b17) b15 (neg2 b19) (neg2 b59) (neg2 b74) b70 b12 b40 b71 (neg2 b30) (neg2 b25)
  have b16 : v 16 := u5x4 h.g11.c1158 b6 (neg2 b69) b12 b75
  have b21 : ¬ v 21 := u8x2 (d11812 v h) b6 b75 b12 (neg2 b19) b71 b73 (neg2 b232)
  have b76 : v 76 := u5x4 h.g11.c1156 b6 (neg2 b69) b12 b75
  have b72 : ¬ v 72 := u5x4 h.g10.c1130 b6 b73 b12 b75
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b18 : v 18 := u5x0 h.g12.c1419 b21 (neg2 b74) b71 (neg2 b76)
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b61 : v 61 := u5x1 h.g20.c2881 b58 (neg2 b94) b71 b72
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  exact u4x4 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59) (neg2 b61)

theorem d11956 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 114 ∨ ¬ v 3 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : ¬ v 6 := u7x0 (d11952 v h) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b15 : v 15 := u7x0 (d11955 v h) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b5 : ¬ v 5 := u8x1 (d11948 v h) (neg2 b15) (neg2 b2) (neg2 b19) (neg2 b74) b71 b105 (neg2 b94)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b75 : ¬ v 75 := u7x1 (d11784 v h) (neg2 b101) b245 b114 (neg2 b76) (neg2 b30) (neg2 b25)
  have b21 : ¬ v 21 := u8x2 (d11812 v h) b6 b75 b12 (neg2 b19) b71 b73 (neg2 b232)
  have b72 : ¬ v 72 := u5x4 h.g10.c1130 b6 b73 b12 b75
  have b18 : v 18 := u5x0 h.g12.c1419 b21 (neg2 b74) b71 (neg2 b76)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b34 : ¬ v 34 := u4x1 (d10305 v h) (neg2 b19) b5 (neg2 b18)
  have b61 : v 61 := u5x1 h.g20.c2881 b58 (neg2 b94) b71 b72
  have b37 : v 37 := u5x1 h.g16.c1899 b34 b70 b71 b40
  exact u4x4 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59) (neg2 b61)

theorem d11957 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 72 ∨ v 5 ∨ ¬ v 19 ∨ ¬ v 59 ∨ v 70 ∨ v 40 ∨ v 71 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b34 : ¬ v 34 := u4x1 (d10305 v h) (neg2 b19) b5 (neg2 b18)
  have b61 : v 61 := u5x1 h.g20.c2881 b58 (neg2 b94) b71 b72
  have b37 : v 37 := u5x1 h.g16.c1899 b34 b70 b71 b40
  exact u4x4 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59) (neg2 b61)

theorem d11958 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 3 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : ¬ v 6 := u7x0 (d11952 v h) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b15 : v 15 := u7x0 (d11955 v h) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b5 : ¬ v 5 := u8x1 (d11948 v h) (neg2 b15) (neg2 b2) (neg2 b19) (neg2 b74) b71 b105 (neg2 b94)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b76 : ¬ v 76 := u8x0 (d11956 v h) b114 (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b14 : v 14 := u5x3 h.g11.c1162 b6 (neg2 b69) b12 b76
  have b75 : v 75 := u5x3 h.g10.c1129 b6 b73 b12 b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b72 : ¬ v 72 := u3x1 h.g30.c3832 (neg2 b211) b12
  have b18 : ¬ v 18 := u9x0 (d11957 v h) b72 b5 (neg2 b19) (neg2 b59) b70 b40 b71 (neg2 b94)
  have b21 : v 21 := u5x1 h.g12.c1415 b18 b70 b23 b72
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b58 : v 58 := u5x0 h.g20.c2881 b61 (neg2 b94) b71 b72
  have b34 : v 34 := u5x0 h.g16.c1899 b37 b70 b71 b40
  exact u4x4 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58) (neg2 b59)

theorem d11959 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b6 : ¬ v 6 := u7x0 (d11952 v h) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b15 : v 15 := u7x0 (d11955 v h) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b5 : ¬ v 5 := u8x1 (d11948 v h) (neg2 b15) (neg2 b2) (neg2 b19) (neg2 b74) b71 b105 (neg2 b94)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b17 : ¬ v 17 := u7x0 (d11958 v h) (neg2 b3) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b76 : ¬ v 76 := u12x0 (d11944 v h) b221 (neg2 b2) b150 b186 b17 (neg2 b74) b40 b71 b33 b105 (neg2 b232)
  have b75 : v 75 := u5x3 h.g10.c1129 b6 b73 b12 b76
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b67 : v 67 := u5x3 h.g15.c1818 b33 b37 b66 b40
  have b34 : v 34 := u5x0 h.g16.c1899 b37 b70 b71 b40
  have b9 : v 9 := u5x0 h.g39.c5154 b37 b153 b189 b61
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b26 : ¬ v 26 := u7x5 (d9148 v h) (neg2 b30) b189 (neg2 b34) b225 b153 (neg2 b2)
  have b29 : ¬ v 29 := u4x2 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b30)
  have b32 : ¬ v 32 := u4x3 h.g1.c83 (neg2 b11) (neg2 b15) (neg2 b30)
  exact u5x5 h.g14.c1655 b26 b29 b70 b71 b32

theorem d11960 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 21 ∨ ¬ v 19 ∨ ¬ v 107 ∨ v 40 ∨ v 33 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  exact u5x5 h.g15.c1818 b33 b37 b66 b67 b40

theorem d11961 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 156 ∨ v 4 ∨ ¬ v 59 ∨ ¬ v 19 ∨ ¬ v 58 ∨ ¬ v 158 ∨ v 69 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  exact u4x4 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19) (neg2 b22)

theorem d11962 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 19 ∨ ¬ v 107 ∨ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b5 : ¬ v 5 := u9x0 (d11961 v h) b156 b4 (neg2 b59) (neg2 b19) (neg2 b58) (neg2 b158) b69 b71
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b21 : ¬ v 21 := u7x1 (d11960 v h) b5 (neg2 b19) (neg2 b107) b40 b33 (neg2 b232)
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b24 : v 24 := u9x0 (d11839 v h) b18 b66 b69 b21 (neg2 b75) b71 (neg2 b30) (neg2 b25)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b19) (neg2 b24)
  exact u5x5 h.g10.c1095 b3 b10 (neg2 b70) b67 b16

theorem d11963 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 21 ∨ ¬ v 19 ∨ ¬ v 107 ∨ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b24 : ¬ v 24 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b19)
  have b17 : v 17 := u5x0 h.g12.c1333 b21 b66 (neg2 b75) b24
  have b18 : v 18 := u9x1 (d11839 v h) b24 b66 b69 b21 (neg2 b75) b71 (neg2 b30) (neg2 b25)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b20 : v 20 := u5x0 h.g13.c1513 b21 b22 (neg2 b75) b24
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b2 : ¬ v 2 := u11x0 (d11827 v h) b79 b78 (neg2 b20) b3 (neg2 b107) (neg2 b6) (neg2 b18) (neg2 b19) b33 (neg2 b232)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  exact u10x10 (d11828 v h) b5 b2 b60 b8 (neg2 b20) (neg2 b17) b3 (neg2 b18) (neg2 b19) b33

theorem d11964 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 4 ∨ ¬ v 18 ∨ ¬ v 5 ∨ v 228 ∨ ¬ v 19 ∨ v 12 ∨ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  have b38 : v 38 := u5x2 h.g15.c1863 b34 b69 b71 b40
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b72 : v 72 := u4x0 (d7862 v h) b71 b2 b11
  have b230 : v 230 := u5x4 h.g41.c5522 b12 b122 b46 b194
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d11965 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 21 ∨ ¬ v 19 ∨ v 12 ∨ ¬ v 107 ∨ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : v 5 := u11x0 (d11963 v h) b21 (neg2 b19) (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b59 : ¬ v 59 := u10x0 (d11962 v h) (neg2 b19) (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b35 : ¬ v 35 := u13x0 (d11964 v h) b4 (neg2 b18) (neg2 b5) b228 (neg2 b19) b12 b3 b40 b71 b33 (neg2 b30) (neg2 b25)
  have b84 : v 84 := u5x1 (d11883 v h) b35 (neg2 b107) b81 (neg2 b232)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b17 : v 17 := u5x0 h.g12.c1331 b21 b66 (neg2 b75) b68
  have b57 : ¬ v 57 := u8x1 (d11869 v h) (neg2 b17) b72 b69 (neg2 b58) (neg2 b75) (neg2 b30) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b189 : ¬ v 189 := u3x1 h.g50.c6985 (neg2 b328) b57
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b46 : v 46 := u5x2 h.g41.c5525 b12 b122 (neg2 b212) b230
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d11966 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 19 ∨ v 12 ∨ ¬ v 107 ∨ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : ¬ v 59 := u10x0 (d11962 v h) (neg2 b19) (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b5 : v 5 := u11x0 (d11963 v h) b21 (neg2 b19) (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b18 : ¬ v 18 := u12x0 (d11965 v h) b21 (neg2 b19) b12 (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b22 : ¬ v 22 := u10x0 (d11843 v h) b266 b59 (neg2 b5) (neg2 b262) (neg2 b19) (neg2 b6) (neg2 b30) (neg2 b25) (neg2 b94)
  have b11 : v 11 := u7x2 (d11173 v h) b22 b18 b176 b69 (neg2 b75) b12
  have b72 : v 72 := u5x4 h.g12.c1376 b18 b69 b22 (neg2 b75)
  have b1 : ¬ v 1 := u4x0 h.g0.c61 (neg2 b11) (neg2 b25) (neg2 b30)
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b9 : v 9 := u8x2 (d11865 v h) (neg2 b72) b1 (neg2 b10) b3 (neg2 b6) (neg2 b107) b33
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d11967 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 5 ∨ v 10 ∨ v 59 ∨ ¬ v 19 ∨ v 12 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b22 : ¬ v 22 := u10x0 (d11843 v h) b266 b59 (neg2 b5) (neg2 b262) (neg2 b19) (neg2 b6) (neg2 b30) (neg2 b25) (neg2 b94)
  have b11 : v 11 := u7x2 (d11173 v h) b22 b18 b176 b69 (neg2 b75) b12
  have b72 : v 72 := u5x4 h.g12.c1376 b18 b69 b22 (neg2 b75)
  have b1 : ¬ v 1 := u4x0 h.g0.c61 (neg2 b11) (neg2 b25) (neg2 b30)
  exact u5x5 (d11874 v h) (neg2 b72) b10 b1 b3 (neg2 b70)

theorem d11968 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 12 ∨ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ v 105 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : ¬ v 59 := u10x0 (d11962 v h) (neg2 b19) (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b21 : v 21 := u11x0 (d11966 v h) (neg2 b19) b12 (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b5 : v 5 := u7x0 (d11960 v h) (neg2 b21) (neg2 b19) (neg2 b107) b40 b33 (neg2 b232)
  have b241 : ¬ v 241 := u4x0 (d7786 v h) b10 b59 b105
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b18 : v 18 := u12x0 (d11967 v h) (neg2 b5) b10 b59 (neg2 b19) b12 (neg2 b75) (neg2 b6) b3 (neg2 b30) (neg2 b25) (neg2 b94)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b35 : ¬ v 35 := u13x0 (d11964 v h) b4 (neg2 b18) (neg2 b5) b228 (neg2 b19) b12 b3 b40 b71 b33 (neg2 b30) (neg2 b25)
  have b84 : v 84 := u5x1 (d11883 v h) b35 (neg2 b107) b81 (neg2 b232)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b67 : v 67 := u5x3 h.g10.c1093 b3 b10 (neg2 b70) b68
  have b187 : ¬ v 187 := u3x0 h.g28.c3674 (neg2 b67) b1
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b37 : v 37 := u9x8 (d10768 v h) (neg2 b84) b206 b170 b242 b241 b205 b169 b136
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d11969 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 9 ∨ v 59 ∨ v 10 ∨ v 72 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 21 ∨ v 197 ∨ ¬ v 107 ∨ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b205 : ¬ v 205 := u3x0 h.g29.c3796 (neg2 b94) b61
  have b169 : ¬ v 169 := u3x0 h.g26.c3564 (neg2 b94) b61
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b84 : v 84 := u5x1 (d11883 v h) b35 (neg2 b107) b81 (neg2 b232)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b68 : ¬ v 68 := u5x1 (d11893 v h) b35 b1 (neg2 b107) (neg2 b232)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b67 : v 67 := u5x3 h.g10.c1093 b3 b10 (neg2 b70) b68
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b187 : ¬ v 187 := u3x0 h.g28.c3674 (neg2 b67) b1
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b37 : v 37 := u9x8 (d10768 v h) (neg2 b84) b206 b170 b242 b241 b205 b169 b136
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b2 : v 2 := u5x0 h.g34.c4429 b34 (neg2 b158) b189 b225
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b199 : ¬ v 199 := u9x0 (d10888 v h) b373 b35 b196 b254 (neg2 b84) b197 b255 b59
  have b64 : ¬ v 64 := u4x3 h.g2.c181 (neg2 b2) (neg2 b15) (neg2 b58)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b48 : v 48 := u5x2 h.g44.c6309 b24 b40 b199 b64
  have b43 : ¬ v 43 := u4x2 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b48)
  have b42 : ¬ v 42 := u4x2 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b48)
  have b86 : ¬ v 86 := u3x1 h.g31.c3969 (neg2 b232) b43
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b41 : v 41 := u4x0 (d11926 v h) b87 b86 (neg2 b116)
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d11970 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 35 ∨ v 9 ∨ v 242 ∨ v 10 ∨ v 1 ∨ v 61 ∨ ¬ v 5 ∨ v 12 ∨ ¬ v 107 ∨ v 3 ∨ v 40 ∨ ¬ v 30 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b27 : ¬ v 27 := u4x0 h.g6.c520 (neg2 b30) (neg2 b35) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b80 : v 80 := u8x2 (d11901 v h) (neg2 b5) (neg2 b35) b79 b78 (neg2 b6) b12 b40
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b208 : ¬ v 208 := u3x1 h.g50.c6989 (neg2 b328) b61
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b225 : ¬ v 225 := u4x1 (d8250 v h) b1 b275 b274
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b29 : v 29 := u3x2 h.g32.c4041 (neg2 b243) (neg2 b80)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b37 : ¬ v 37 := u4x2 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b38)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d11971 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 59 ∨ v 10 ∨ v 72 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 21 ∨ v 197 ∨ v 12 ∨ ¬ v 107 ∨ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b205 : ¬ v 205 := u3x0 h.g29.c3796 (neg2 b94) b61
  have b169 : ¬ v 169 := u3x0 h.g26.c3564 (neg2 b94) b61
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b35 : v 35 := u17x0 (d11969 v h) b9 b59 b10 b72 (neg2 b18) (neg2 b5) (neg2 b21) b197 (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b38 : ¬ v 38 := u14x0 (d11970 v h) (neg2 b35) b9 b242 b10 b1 b61 (neg2 b5) b12 (neg2 b107) b3 b40 (neg2 b30) (neg2 b232)
  have b34 : v 34 := u5x0 h.g15.c1863 b69 b38 b71 b40
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b67 : v 67 := u5x3 h.g15.c1818 b33 b37 b66 b40
  have b116 : v 116 := u4x1 (d7748 v h) b1 b114 (neg2 b67)
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u9x9 (d10768 v h) (neg2 b84) b206 b170 b242 b241 b205 b169 b136 b37

theorem d11972 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 11 ∨ v 66 ∨ ¬ v 9 ∨ v 10 ∨ v 1 ∨ ¬ v 5 ∨ v 12 ∨ ¬ v 6 ∨ v 3 ∨ v 40 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b67 : v 67 := u5x3 h.g15.c1818 b33 b37 b66 b40
  have b39 : v 39 := u5x3 h.g15.c1842 b33 b37 b38 b40
  have b115 : ¬ v 115 := u3x0 h.g23.c3210 (neg2 b67) b1
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  exact u5x5 h.g10.c1108 b3 b10 b12 b14 b68

theorem d11973 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 10 ∨ v 72 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 21 ∨ v 12 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b3 : ¬ v 3 := u6x0 (d11959 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u10x0 (d11968 v h) b12 b3 b40 b71 b33 (neg2 b30) b105 (neg2 b25) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b9 : v 9 := u17x0 (d11971 v h) b59 b10 b72 (neg2 b18) (neg2 b5) (neg2 b21) b197 b12 (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b27 : ¬ v 27 := u4x2 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b30)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b35 : ¬ v 35 := u12x0 (d11972 v h) (neg2 b11) b66 (neg2 b9) b10 b1 (neg2 b5) b12 (neg2 b6) b3 b40 b33
  have b84 : v 84 := u5x1 (d11883 v h) b35 (neg2 b107) b81 (neg2 b232)
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b68 : ¬ v 68 := u5x1 (d11893 v h) b35 b1 (neg2 b107) (neg2 b232)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b67 : v 67 := u5x3 h.g10.c1093 b3 b10 (neg2 b70) b68
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b187 : ¬ v 187 := u3x0 h.g28.c3674 (neg2 b67) b1
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b8 : v 8 := u5x0 h.g12.c1248 b10 b78 b79 b16
  have b36 : v 36 := u5x0 h.g17.c2061 b37 b78 b79 b40
  exact u4x4 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b36) (neg2 b39)

theorem d11974 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 27 ∨ v 2 ∨ ¬ v 59 ∨ v 10 ∨ v 1 ∨ v 61 ∨ ¬ v 18 ∨ v 74 ∨ v 3 ∨ v 113 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b68 : ¬ v 68 := u5x1 (d11893 v h) b35 b1 (neg2 b107) (neg2 b232)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b67 : v 67 := u5x3 h.g10.c1093 b3 b10 (neg2 b70) b68
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b57 : v 57 := u5x0 h.g20.c2806 b61 (neg2 b94) b63 b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  exact u7x7 (d11318 v h) b74 b43 (neg2 b41) b27 b76 b73 (neg2 b25)

theorem d11975 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 72 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 21 ∨ v 12 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b3 : ¬ v 3 := u6x0 (d11959 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u10x0 (d11968 v h) b12 b3 b40 b71 b33 (neg2 b30) b105 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b59 : v 59 := u12x0 (d11973 v h) b10 b72 (neg2 b18) (neg2 b5) (neg2 b21) b12 b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b27 : ¬ v 27 := u4x2 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b30)
  have b35 : v 35 := u14x0 (d11974 v h) b27 b2 (neg2 b59) b10 b1 b61 (neg2 b18) b74 b3 b113 b73 (neg2 b25) (neg2 b232)
  have b34 : ¬ v 34 := u4x0 h.g8.c680 (neg2 b35) (neg2 b58) (neg2 b59)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  exact u5x5 h.g15.c1863 b34 b69 b38 b71 b40

theorem d11976 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 11 ∨ ¬ v 59 ∨ ¬ v 5 ∨ ¬ v 58 ∨ v 69 ∨ v 40 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u4x0 h.g8.c680 (neg2 b35) (neg2 b58) (neg2 b59)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  exact u5x5 h.g15.c1863 b34 b69 b38 b71 b40

theorem d11977 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 10 ∨ v 72 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 21 ∨ v 12 ∨ ¬ v 107 ∨ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b35 : ¬ v 35 := u8x0 (d11976 v h) (neg2 b11) (neg2 b59) (neg2 b5) (neg2 b58) b69 b40 b71
  have b84 : v 84 := u5x1 (d11883 v h) b35 (neg2 b107) b81 (neg2 b232)
  have b68 : ¬ v 68 := u5x1 (d11893 v h) b35 b1 (neg2 b107) (neg2 b232)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b37 : v 37 := u13x0 (d11868 v h) b188 b224 b68 b1 (neg2 b10) (neg2 b5) b3 (neg2 b6) (neg2 b58) (neg2 b107) b71 b33
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  exact u5x5 h.g41.c5524 b12 b122 b46 b194 b62

theorem d11978 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 229 ∨ v 34 ∨ v 225 ∨ v 228 ∨ v 227 ∨ v 12 ∨ v 3 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d11979 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 2 ∨ v 68 ∨ v 72 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 21 ∨ v 74 ∨ ¬ v 75 ∨ v 114 ∨ v 69 ∨ v 71 ∨ v 113 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b57 : ¬ v 57 := u4x2 h.g8.c729 (neg2 b41) (neg2 b42) (neg2 b58)
  have b17 : ¬ v 17 := u4x0 h.g5.c421 (neg2 b18) (neg2 b41) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g5.c430 (neg2 b18) (neg2 b21) (neg2 b42)
  have b63 : v 63 := u5x3 h.g20.c2806 b57 b61 (neg2 b94) b68
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b47 : v 47 := u5x3 h.g18.c2309 b43 b45 b74 b76
  exact u4x4 h.g8.c740 (neg2 b42) (neg2 b47) (neg2 b58) (neg2 b63)

theorem d11980 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 10 ∨ v 72 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 21 ∨ v 197 ∨ v 161 ∨ v 74 ∨ v 12 ∨ ¬ v 107 ∨ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b59 : ¬ v 59 := u15x0 (d11977 v h) (neg2 b10) b72 (neg2 b18) (neg2 b5) (neg2 b21) b12 (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b84 : v 84 := u5x1 (d11883 v h) b35 (neg2 b107) b81 (neg2 b232)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b68 : ¬ v 68 := u5x1 (d11893 v h) b35 b1 (neg2 b107) (neg2 b232)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b37 : v 37 := u13x0 (d11868 v h) b188 b224 b68 b1 (neg2 b10) (neg2 b5) b3 (neg2 b6) (neg2 b58) (neg2 b107) b71 b33
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b2 : v 2 := u11x0 (d11978 v h) b229 b34 b225 b228 b227 b12 b3 b33 (neg2 b30) (neg2 b25)
  have b41 : ¬ v 41 := u16x0 (d11979 v h) (neg2 b2) b68 b72 (neg2 b18) (neg2 b5) (neg2 b21) b74 (neg2 b75) b114 b69 b71 b113 (neg2 b30) (neg2 b25) (neg2 b94)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b64 : ¬ v 64 := u4x3 h.g2.c181 (neg2 b2) (neg2 b15) (neg2 b58)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b199 : v 199 := u5x3 h.g44.c6291 b24 b40 b163 b64
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  exact u9x9 (d10888 v h) (neg2 b199) b373 b35 b196 b254 (neg2 b84) b197 b255 b59

theorem d11981 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 21 ∨ v 12 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b3 : ¬ v 3 := u6x0 (d11959 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u10x0 (d11968 v h) b12 b3 b40 b71 b33 (neg2 b30) b105 (neg2 b25) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b10 : v 10 := u11x0 (d11975 v h) b72 (neg2 b18) (neg2 b5) (neg2 b21) b12 b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b35 : v 35 := u18x0 (d11980 v h) (neg2 b10) b72 (neg2 b18) (neg2 b5) (neg2 b21) b197 b161 b74 b12 (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b189 : v 189 := u5x3 h.g39.c5154 b9 b37 b153 b61
  have b41 : v 41 := u4x2 (d11056 v h) (neg2 b189) b4 b3
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b57 : ¬ v 57 := u4x2 h.g8.c729 (neg2 b41) (neg2 b42) (neg2 b58)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  exact u4x4 h.g50.c6992 (neg2 b94) b326 b327 b328

theorem d11982 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 5 ∨ v 12 ∨ ¬ v 107 ∨ ¬ v 6 ∨ v 3 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b11 : v 11 := u7x0 (d11504 v h) b210 b174 b246 b175 b211 b247
  have b1 : ¬ v 1 := u4x0 h.g0.c61 (neg2 b11) (neg2 b25) (neg2 b30)
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b9 : v 9 := u8x2 (d11865 v h) (neg2 b72) b1 (neg2 b10) b3 (neg2 b6) (neg2 b107) b33
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d11983 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 21 ∨ v 12 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u6x0 (d11959 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u10x0 (d11968 v h) b12 b3 b40 b71 b33 (neg2 b30) b105 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b72 : ¬ v 72 := u9x0 (d11982 v h) (neg2 b5) b12 (neg2 b107) (neg2 b6) b3 b33 (neg2 b30) (neg2 b25)
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b18 : ¬ v 18 := u10x1 (d11981 v h) b72 (neg2 b5) (neg2 b21) b12 b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b17 : ¬ v 17 := u4x0 h.g4.c369 (neg2 b22) (neg2 b25) (neg2 b30)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b230 : ¬ v 230 := u12x0 (d10009 v h) b283 b367 b339 b365 b337 b281 b282 b338 b366 b74 b18
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b41 : v 41 := u5x2 h.g33.c4194 b3 b33 b194 b230
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b122 : v 122 := u5x1 h.g41.c5522 b12 b46 b194 b230
  have b48 : v 48 := u5x2 h.g44.c6226 b16 b40 b194 b230
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  exact u4x4 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42) (neg2 b48)

theorem d11984 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 19 ∨ ¬ v 107 ∨ v 3 ∨ v 33 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b198 : ¬ v 198 := u6x0 (d11881 v h) b5 b3 (neg2 b107) b33 (neg2 b232)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b35 : ¬ v 35 := u7x6 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33
  have b84 : v 84 := u5x1 (d11883 v h) b35 (neg2 b107) b81 (neg2 b232)
  exact u3x3 h.g26.c3520 (neg2 b162) (neg2 b84) b35

theorem d11985 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 18 ∨ ¬ v 163 ∨ v 199 ∨ v 188 ∨ v 224 ∨ ¬ v 84 ∨ v 21 ∨ v 72 ∨ v 161 ∨ ¬ v 107 ∨ v 186 ∨ v 222 ∨ v 153 ∨ v 69 ∨ v 40 ∨ v 71 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b68 : ¬ v 68 := u5x1 (d11893 v h) b35 b1 (neg2 b107) (neg2 b232)
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b17 : ¬ v 17 := u4x0 h.g5.c421 (neg2 b18) (neg2 b41) (neg2 b42)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b66 : v 66 := u5x2 h.g12.c1331 b17 b21 (neg2 b75) b68
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b64 : ¬ v 64 := u4x3 h.g2.c181 (neg2 b2) (neg2 b15) (neg2 b58)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  exact u5x5 h.g44.c6309 b24 b40 b48 b199 b64

theorem d11986 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 68 ∨ ¬ v 18 ∨ v 199 ∨ v 188 ∨ v 224 ∨ v 21 ∨ v 72 ∨ ¬ v 75 ∨ v 186 ∨ v 222 ∨ ¬ v 58 ∨ v 153 ∨ v 69 ∨ v 40 ∨ v 71 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b17 : ¬ v 17 := u4x0 h.g5.c421 (neg2 b18) (neg2 b41) (neg2 b42)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b66 : v 66 := u5x2 h.g12.c1331 b17 b21 (neg2 b75) b68
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b64 : ¬ v 64 := u4x3 h.g2.c181 (neg2 b2) (neg2 b15) (neg2 b58)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  exact u5x5 h.g44.c6309 b24 b40 b48 b199 b64

theorem d11987 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 35 ∨ ¬ v 18 ∨ ¬ v 163 ∨ v 199 ∨ ¬ v 84 ∨ v 21 ∨ v 72 ∨ ¬ v 5 ∨ v 161 ∨ ¬ v 107 ∨ ¬ v 6 ∨ v 160 ∨ ¬ v 58 ∨ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b41 : ¬ v 41 := u18x0 (d11986 v h) b68 (neg2 b18) b199 b188 b224 b21 b72 (neg2 b75) b186 b222 (neg2 b58) b153 b69 b40 b71 (neg2 b30) (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  exact u13x13 (d11868 v h) b37 b188 b224 b68 b1 (neg2 b10) (neg2 b5) b3 (neg2 b6) (neg2 b58) (neg2 b107) b71 b33

theorem d11988 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 199 ∨ ¬ v 84 ∨ v 21 ∨ v 72 ∨ ¬ v 5 ∨ v 161 ∨ ¬ v 107 ∨ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b35 : v 35 := u20x0 (d11985 v h) (neg2 b18) (neg2 b163) b199 b188 b224 (neg2 b84) b21 b72 b161 (neg2 b107) b186 b222 b153 b69 b40 b71 (neg2 b30) (neg2 b25) (neg2 b232)
  have b68 : v 68 := u20x0 (d11987 v h) (neg2 b35) (neg2 b18) (neg2 b163) b199 (neg2 b84) b21 b72 (neg2 b5) b161 (neg2 b107) (neg2 b6) b160 (neg2 b58) b3 b40 b71 b33 (neg2 b30) (neg2 b25)
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b10 : v 10 := u5x1 h.g10.c1095 b3 (neg2 b70) b67 b16
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d11989 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 189 ∨ v 224 ∨ v 1 ∨ ¬ v 5 ∨ ¬ v 107 ∨ v 3 ∨ v 40 ∨ v 33 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b35 : v 35 := u5x0 (d11893 v h) (neg2 b68) b1 (neg2 b107) (neg2 b232)
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b10 : v 10 := u5x1 h.g10.c1095 b3 (neg2 b70) b67 b16
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d11990 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 84 ∨ v 21 ∨ v 72 ∨ ¬ v 5 ∨ v 161 ∨ v 327 ∨ ¬ v 107 ∨ v 3 ∨ v 40 ∨ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u15x0 (d11988 v h) b199 (neg2 b84) b21 b72 (neg2 b5) b161 (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b57 : ¬ v 57 := u8x1 (d11869 v h) (neg2 b17) b72 b69 (neg2 b58) (neg2 b75) (neg2 b30) (neg2 b25)
  have b18 : v 18 := u5x0 h.g12.c1376 b69 b22 (neg2 b75) b72
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b189 : ¬ v 189 := u3x1 h.g50.c6985 (neg2 b328) b57
  have b68 : ¬ v 68 := u10x0 (d11989 v h) b189 b224 b1 (neg2 b5) (neg2 b107) b3 b40 b33 (neg2 b232)
  have b41 : ¬ v 41 := u18x0 (d11986 v h) b68 (neg2 b18) b199 b188 b224 b21 b72 (neg2 b75) b186 b222 (neg2 b58) b153 b69 b40 b71 (neg2 b30) (neg2 b25)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d11991 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 199 ∨ v 72 ∨ ¬ v 5 ∨ v 12 ∨ ¬ v 107 ∨ v 114 ∨ v 69 ∨ v 40 ∨ v 71 ∨ v 113 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b328 : v 328 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b59 : v 59 := u3x2 h.g50.c6987 (neg2 b328) (neg2 b199)
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b35 : ¬ v 35 := u8x0 (d11976 v h) (neg2 b11) (neg2 b59) (neg2 b5) (neg2 b58) b69 b40 b71
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b46 : v 46 := u5x2 h.g41.c5527 b12 b122 (neg2 b212) b62
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b41 : ¬ v 41 := u4x2 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b46)
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b86 : ¬ v 86 := u3x1 h.g31.c3969 (neg2 b232) b43
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  exact u4x4 (d11926 v h) b41 b87 b86 (neg2 b116)

theorem d11992 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ v 1 ∨ v 21 ∨ v 72 ∨ ¬ v 5 ∨ v 74 ∨ ¬ v 75 ∨ v 114 ∨ ¬ v 58 ∨ v 69 ∨ v 113 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b326 : v 326 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b140 : v 140 := u2x1 h.g50.c6968 (neg2 b326)
  have b57 : v 57 := u2x1 (d8073 v h) (neg2 b326)
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b17 : ¬ v 17 := u8x0 (d11869 v h) (neg2 b57) b72 b69 (neg2 b58) (neg2 b75) (neg2 b30) (neg2 b25)
  have b27 : ¬ v 27 := u4x2 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b30)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b76 : ¬ v 76 := u5x4 (d11743 v h) b17 (neg2 b75) b114 b113
  have b59 : v 59 := u7x1 (d11310 v h) b74 (neg2 b57) b27 b76 b73 (neg2 b25)
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  exact u5x5 h.g12.c1331 b17 b21 b66 (neg2 b75) b68

theorem d11993 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 189 ∨ v 1 ∨ ¬ v 5 ∨ ¬ v 107 ∨ v 3 ∨ v 40 ∨ v 33 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b224 : ¬ v 224 := u3x0 h.g30.c3914 (neg2 b68) b1
  exact u10x10 (d11989 v h) (neg2 b68) b189 b224 b1 (neg2 b5) (neg2 b107) b3 b40 b33 (neg2 b232)

theorem d11994 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b3 : ¬ v 3 := u6x0 (d11959 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b19 : ¬ v 19 := u10x0 (d11968 v h) b12 b3 b40 b71 b33 (neg2 b30) b105 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b72 : ¬ v 72 := u9x0 (d11982 v h) (neg2 b5) b12 (neg2 b107) (neg2 b6) b3 b33 (neg2 b30) (neg2 b25)
  have b21 : ¬ v 21 := u8x1 (d11983 v h) (neg2 b5) b12 b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b326 : ¬ v 326 := u14x0 (d11992 v h) b1 b21 b72 (neg2 b5) b74 (neg2 b75) b114 (neg2 b58) b69 b113 (neg2 b30) b73 (neg2 b25)
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b199 : ¬ v 199 := u14x1 (d11991 v h) (neg2 b328) b72 (neg2 b5) b12 (neg2 b107) b114 b69 b40 b71 b113 (neg2 b30) (neg2 b25) (neg2 b232)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b84 : ¬ v 84 := u15x1 (d11990 v h) b199 b21 b72 (neg2 b5) b161 b327 (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b35 : v 35 := u5x0 (d11883 v h) b84 (neg2 b107) b81 (neg2 b232)
  have b127 : ¬ v 127 := u6x1 (d11891 v h) b84 b125 (neg2 b107) b81 (neg2 b232)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b57 : ¬ v 57 := u8x1 (d11869 v h) (neg2 b17) b72 b69 (neg2 b58) (neg2 b75) (neg2 b30) (neg2 b25)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b189 : ¬ v 189 := u3x1 h.g50.c6985 (neg2 b328) b57
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b68 : ¬ v 68 := u9x0 (d11993 v h) b189 b1 (neg2 b5) (neg2 b107) b3 b40 b33 (neg2 b232)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b225 : v 225 := u5x4 h.g39.c5152 b9 b37 b153 b189
  have b38 : v 38 := u5x2 h.g15.c1839 b33 b37 (neg2 b83) b40
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  exact u3x3 h.g46.c6550 (neg2 b275) (neg2 b212) b11

theorem d11995 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 12 ∨ ¬ v 6 ∨ v 69 ∨ v 40 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  exact u5x5 h.g15.c1863 b34 b69 b38 b71 b40

theorem d11997 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 14 ∨ ¬ v 38 ∨ v 188 ∨ v 224 ∨ v 1 ∨ ¬ v 5 ∨ ¬ v 12 ∨ ¬ v 107 ∨ ¬ v 6 ∨ ¬ v 58 ∨ v 3 ∨ v 71 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b10 : v 10 := u5x1 h.g10.c1099 b3 (neg2 b70) b14 b68
  have b37 : v 37 := u13x0 (d11868 v h) b188 b224 b68 b1 (neg2 b10) (neg2 b5) b3 (neg2 b6) (neg2 b58) (neg2 b107) b71 b33
  exact u4x4 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37) (neg2 b38)

theorem d11998 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 39 ∨ v 68 ∨ v 188 ∨ v 224 ∨ v 1 ∨ ¬ v 5 ∨ ¬ v 12 ∨ ¬ v 107 ∨ ¬ v 6 ∨ ¬ v 58 ∨ v 3 ∨ v 71 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b14 : ¬ v 14 := u4x1 h.g3.c278 (neg2 b12) (neg2 b38) (neg2 b39)
  exact u14x14 (d11997 v h) b68 b14 (neg2 b38) b188 b224 b1 (neg2 b5) (neg2 b12) (neg2 b107) (neg2 b6) (neg2 b58) b3 b71 b33

theorem d11999 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 225 ∨ ¬ v 84 ∨ v 246 ∨ v 306 ∨ v 11 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b247 : ¬ v 247 := u3x0 h.g32.c4067 (neg2 b84) b38
  have b189 : v 189 := u5x3 h.g41.c5477 b11 b38 b153 b225
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d12000 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 5 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u6x0 (d11959 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b12 : v 12 := u6x0 (d11994 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b1 : ¬ v 1 := u5x0 (d11265 v h) b72 (neg2 b30) b71 (neg2 b25)
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b35 : ¬ v 35 := u8x0 (d11995 v h) (neg2 b2) (neg2 b5) (neg2 b12) (neg2 b6) b69 b40 b71
  have b84 : v 84 := u5x1 (d11883 v h) b35 (neg2 b107) b81 (neg2 b232)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b68 : ¬ v 68 := u5x1 (d11893 v h) b35 b1 (neg2 b107) (neg2 b232)
  have b38 : v 38 := u7x0 (d11999 v h) b225 (neg2 b84) b246 b306 b11 b3
  have b39 : ¬ v 39 := u14x1 (d11998 v h) (neg2 b38) b68 b188 b224 b1 (neg2 b5) (neg2 b12) (neg2 b107) (neg2 b6) (neg2 b58) b3 b71 b33
  have b74 : v 74 := u5x2 h.g16.c1932 b35 b73 b39 b40
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d12001 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b12 : v 12 := u6x0 (d11994 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b3 : ¬ v 3 := u6x0 (d11959 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b72 : v 72 := u7x0 (d12000 v h) (neg2 b5) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b38 : ¬ v 38 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35)
  have b2 : ¬ v 2 := u8x1 (d11995 v h) (neg2 b35) (neg2 b5) (neg2 b12) (neg2 b6) b69 b40 b71
  have b34 : v 34 := u5x0 h.g15.c1863 b69 b38 b71 b40
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b68 : ¬ v 68 := u4x3 (d7863 v h) b71 b2 b11
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b67 : v 67 := u7x2 (d8760 v h) b68 b66 b3 (neg2 b6) b33 (neg2 b35)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d12002 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b40 : ¬ v 40 := u6x0 (d11898 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u6x0 (d11959 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b5 : ¬ v 5 := u6x0 (d12001 v h) b71 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b19 : v 19 := u6x1 (d11984 v h) b5 (neg2 b107) b3 b33 (neg2 b232)
  have b21 : ¬ v 21 := u7x1 (d11960 v h) b5 (neg2 b19) (neg2 b107) b40 b33 (neg2 b232)
  exact u11x11 (d11963 v h) b5 b21 (neg2 b19) (neg2 b107) b3 b40 b71 b33 (neg2 b30) (neg2 b25) (neg2 b232)

theorem d12003 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 107 ∨ v 3 ∨ ¬ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b19 : v 19 := u6x1 (d11984 v h) b5 (neg2 b107) b3 b33 (neg2 b232)
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b21 : ¬ v 21 := u4x1 h.g4.c407 (neg2 b19) (neg2 b35) (neg2 b37)
  have b16 : v 16 := u5x4 h.g10.c1098 b3 b10 (neg2 b70) (neg2 b71)
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b24 : ¬ v 24 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b19)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b17 : v 17 := u5x0 h.g12.c1333 b21 b66 (neg2 b75) b24
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  exact u5x5 (d8301 v h) b11 b22 b209 (neg2 b68) b5

theorem d12004 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 19 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 262 ∨ ¬ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b15 : ¬ v 15 := u4x1 h.g0.c46 (neg2 b5) (neg2 b19) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b19) (neg2 b24)
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  exact u8x8 (d11615 v h) (neg2 b71) b184 b254 b218 b148 b217 b16 b253

theorem d12005 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 21 ∨ v 24 ∨ ¬ v 19 ∨ ¬ v 5 ∨ v 72 ∨ ¬ v 75 ∨ v 114 ∨ v 186 ∨ v 222 ∨ ¬ v 158 ∨ v 115 ∨ v 187 ∨ v 223 ∨ v 69 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b17 : v 17 := u5x0 h.g12.c1333 b21 b66 (neg2 b75) b24
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b57 : ¬ v 57 := u8x1 (d11869 v h) (neg2 b17) b72 b69 (neg2 b58) (neg2 b75) (neg2 b30) (neg2 b25)
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b18 : v 18 := u5x0 h.g12.c1376 b69 b22 (neg2 b75) b72
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  exact u4x4 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58) (neg2 b61)

theorem d12006 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 19 ∨ ¬ v 5 ∨ v 72 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 262 ∨ v 69 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  exact u10x10 (d11843 v h) (neg2 b22) b266 b59 (neg2 b5) (neg2 b262) (neg2 b19) (neg2 b6) (neg2 b30) (neg2 b25) (neg2 b94)

theorem d12007 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 19 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b2 : ¬ v 2 := u11x0 (d12006 v h) (neg2 b19) (neg2 b5) b72 (neg2 b75) (neg2 b6) (neg2 b262) b69 (neg2 b30) (neg2 b25) (neg2 b94)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b24 : ¬ v 24 := u7x0 (d12004 v h) (neg2 b19) (neg2 b5) (neg2 b6) (neg2 b70) (neg2 b262) (neg2 b71)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b17 : v 17 := u5x0 h.g12.c1333 b21 b66 (neg2 b75) b24
  have b67 : v 67 := u20x1 (d12005 v h) b66 b21 b24 (neg2 b19) (neg2 b5) b72 (neg2 b75) b114 b186 b222 (neg2 b158) b115 b187 b223 b69 b33 (neg2 b30) (neg2 b25) (neg2 b94)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : v 11 := u5x2 h.g9.c807 b2 b69 (neg2 b67) b72
  have b18 : v 18 := u5x0 h.g12.c1376 b69 b22 (neg2 b75) b72
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b41 : v 41 := u6x1 (d11220 v h) (neg2 b71) b4 b122 b3 b12
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d12008 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 71 ∨ v 33 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b21 : v 21 := u11x0 (d12007 v h) (neg2 b19) (neg2 b5) (neg2 b75) (neg2 b6) b3 (neg2 b71) b33 (neg2 b30) (neg2 b25) (neg2 b94)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b68 : v 68 := u5x4 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d12009 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 3 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b5 : v 5 := u8x0 (d12003 v h) (neg2 b107) b3 (neg2 b71) b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u10x0 (d12008 v h) (neg2 b5) (neg2 b75) (neg2 b6) b3 (neg2 b71) b33 (neg2 b30) (neg2 b25) (neg2 b94)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b13 : v 13 := u5x3 h.g9.c811 b2 b69 b11 (neg2 b68)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b31 : ¬ v 31 := u4x3 h.g0.c62 (neg2 b1) (neg2 b13) (neg2 b25)
  have b76 : v 76 := u5x4 h.g14.c1686 b27 b73 b74 b31
  have b80 : ¬ v 80 := u5x4 h.g14.c1687 b27 b73 b74 b31
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  exact u3x3 h.g28.c3727 (neg2 b195) (neg2 b77) b27

theorem d12010 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 198 ∨ ¬ v 13 ∨ v 197 ∨ v 74 ∨ ¬ v 5 ∨ ¬ v 107 ∨ v 196 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b31 : ¬ v 31 := u4x3 h.g0.c62 (neg2 b1) (neg2 b13) (neg2 b25)
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b80 : ¬ v 80 := u5x4 h.g14.c1687 b27 b73 b74 b31
  have b77 : ¬ v 77 := u3x1 h.g28.c3727 (neg2 b195) b27
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d12011 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 2 ∨ ¬ v 21 ∨ v 68 ∨ v 197 ∨ v 74 ∨ ¬ v 5 ∨ v 72 ∨ ¬ v 84 ∨ v 187 ∨ v 223 ∨ v 3 ∨ v 33 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b35 : ¬ v 35 := u7x6 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b1 : ¬ v 1 := u11x0 (d12010 v h) b198 (neg2 b13) b197 b74 (neg2 b5) (neg2 b107) b196 b73 (neg2 b25) (neg2 b232)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b18 : ¬ v 18 := u4x0 h.g4.c402 (neg2 b21) (neg2 b34) (neg2 b37)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  exact u5x5 h.g12.c1376 b18 b69 b22 (neg2 b75) b72

theorem d12012 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 21 ∨ v 3 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b5 : v 5 := u8x0 (d12003 v h) (neg2 b107) b3 (neg2 b71) b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b68 : ¬ v 68 := u6x0 (d12009 v h) b3 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b19 : ¬ v 19 := u10x0 (d12008 v h) (neg2 b5) (neg2 b75) (neg2 b6) b3 (neg2 b71) b33 (neg2 b30) (neg2 b25) (neg2 b94)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b11 : v 11 := u16x0 (d12011 v h) b2 (neg2 b21) b68 b197 b74 (neg2 b5) b72 (neg2 b84) b187 b223 b3 b33 b73 (neg2 b25) (neg2 b232)
  have b1 : ¬ v 1 := u4x0 h.g0.c61 (neg2 b11) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b41 : v 41 := u6x1 (d11220 v h) (neg2 b71) b4 b122 b3 b12
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d12013 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 84 ∨ ¬ v 107 ∨ v 3 ∨ ¬ v 71 ∨ v 118 ∨ ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b27 : ¬ v 27 := u4x2 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b30)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b122 : v 122 := u5x1 h.g41.c5522 b12 b46 b194 b230
  have b38 : v 38 := u5x1 h.g42.c5576 b12 b46 b194 b230
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  exact u3x3 h.g25.c3462 (neg2 b154) (neg2 b77) b26

theorem d12014 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 3 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b5 : v 5 := u8x0 (d12003 v h) (neg2 b107) b3 (neg2 b71) b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b68 : ¬ v 68 := u6x0 (d12009 v h) b3 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : ¬ v 19 := u10x0 (d12008 v h) (neg2 b5) (neg2 b75) (neg2 b6) b3 (neg2 b71) b33 (neg2 b30) (neg2 b25) (neg2 b94)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b2 : v 2 := u7x0 (d12012 v h) (neg2 b21) b3 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b329 : ¬ v 329 := u2x0 (d8074 v h) b1
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b14 : ¬ v 14 := u4x1 h.g3.c276 (neg2 b10) (neg2 b37) (neg2 b39)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b330 : ¬ v 330 := u2x0 h.g50.c7001 b180
  have b11 : ¬ v 11 := u11x0 (d12013 v h) (neg2 b2) (neg2 b5) (neg2 b84) (neg2 b107) b3 (neg2 b71) b118 (neg2 b30) (neg2 b25) (neg2 b232)
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c275 (neg2 b10) (neg2 b37) (neg2 b38)
  have b31 : ¬ v 31 := u4x1 h.g6.c530 (neg2 b30) (neg2 b38) (neg2 b39)
  have b18 : v 18 := u5x0 h.g12.c1376 b69 b22 (neg2 b75) b72
  have b76 : ¬ v 76 := u8x7 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b34 : ¬ v 34 := u7x1 (d9480 v h) (neg2 b21) b153 (neg2 b18) b189 b225 (neg2 b2)
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b27 : v 27 := u5x0 h.g14.c1686 b73 b74 b31 b76
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b57 : ¬ v 57 := u4x2 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b63)
  have b331 : ¬ v 331 := u3x0 h.g51.c7015 (neg2 b212) b11
  have b293 : ¬ v 293 := u3x0 h.g47.c6699 (neg2 b212) b46
  have b67 : v 67 := u5x3 h.g20.c2800 b57 b61 (neg2 b94) b68
  have b332 : v 332 := u5x4 h.g51.c7025 (neg2 b67) b329 b330 b331
  have b294 : v 294 := u4x3 h.g47.c6710 (neg2 b85) b292 b293
  have b244 : ¬ v 244 := u3x1 h.g51.c7022 (neg2 b332) b9
  exact u2x2 h.g47.c6702 (neg2 b294) b244

theorem d12015 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 3 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : ¬ v 21 := u6x0 (d12014 v h) b3 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b5 : v 5 := u8x0 (d12003 v h) (neg2 b107) b3 (neg2 b71) b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b68 : ¬ v 68 := u6x0 (d12009 v h) b3 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : ¬ v 19 := u10x0 (d12008 v h) (neg2 b5) (neg2 b75) (neg2 b6) b3 (neg2 b71) b33 (neg2 b30) (neg2 b25) (neg2 b94)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b11 : ¬ v 11 := u11x0 (d12013 v h) (neg2 b2) (neg2 b5) (neg2 b84) (neg2 b107) b3 (neg2 b71) b118 (neg2 b30) (neg2 b25) (neg2 b232)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b326 : ¬ v 326 := u14x0 (d11992 v h) b1 b21 b72 (neg2 b5) b74 (neg2 b75) b114 (neg2 b58) b69 b113 (neg2 b30) b73 (neg2 b25)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b12 : ¬ v 12 := u4x1 h.g3.c275 (neg2 b10) (neg2 b37) (neg2 b38)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b122 : v 122 := u5x1 h.g41.c5522 b12 b46 b194 b230
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b92 : v 92 := u2x1 h.g30.c3830 (neg2 b211)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b42 : ¬ v 42 := u4x1 h.g8.c701 (neg2 b41) (neg2 b49) (neg2 b50)
  have b55 : v 55 := u5x3 h.g19.c2599 b51 b73 b54 (neg2 b92)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  exact u4x4 h.g8.c706 (neg2 b41) (neg2 b47) (neg2 b49) (neg2 b55)

theorem d12016 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 57 ∨ v 22 ∨ v 2 ∨ ¬ v 10 ∨ v 68 ∨ v 74 ∨ v 72 ∨ ¬ v 84 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 3 ∨ v 33 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b76 : ¬ v 76 := u8x7 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b35 : ¬ v 35 := u7x6 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b63 : ¬ v 63 := u4x3 h.g8.c696 (neg2 b37) (neg2 b39) (neg2 b61)
  exact u5x5 h.g21.c2914 b59 b73 (neg2 b94) b63 b76

theorem d12017 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b5 : v 5 := u8x0 (d12003 v h) (neg2 b107) b3 (neg2 b71) b33 (neg2 b30) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u10x0 (d12008 v h) (neg2 b5) (neg2 b75) (neg2 b6) b3 (neg2 b71) b33 (neg2 b30) (neg2 b25) (neg2 b94)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b68 : ¬ v 68 := u6x0 (d12009 v h) b3 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b21 : ¬ v 21 := u6x0 (d12014 v h) b3 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b2 : ¬ v 2 := u6x0 (d12015 v h) b3 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b17 : v 17 := u5x0 h.g12.c1331 b21 b66 (neg2 b75) b68
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b57 : ¬ v 57 := u8x1 (d11869 v h) (neg2 b17) b72 b69 (neg2 b58) (neg2 b75) (neg2 b30) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b11 : v 11 := u15x0 (d12016 v h) b57 b22 b2 (neg2 b10) b68 b74 b72 (neg2 b84) (neg2 b75) (neg2 b6) b3 b33 b73 (neg2 b94)
  have b1 : ¬ v 1 := u4x0 h.g0.c61 (neg2 b11) (neg2 b25) (neg2 b30)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b37 : v 37 := u9x0 (d11860 v h) b225 b188 b9 (neg2 b10) b185 b3 (neg2 b6) (neg2 b107)
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b63 : v 63 := u5x3 h.g20.c2806 b57 b61 (neg2 b94) b68
  exact u4x4 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58) (neg2 b63)

theorem d12018 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 37 ∨ v 74 ∨ v 2 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b76 : ¬ v 76 := u9x0 (d11928 v h) b82 (neg2 b75) (neg2 b6) (neg2 b3) b81 b73 (neg2 b25) (neg2 b232)
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b40 : v 40 := u12x7 (d11909 v h) b74 b76 b82 (neg2 b75) b79 (neg2 b6) (neg2 b3) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b16 : ¬ v 16 := u4x1 h.g3.c277 (neg2 b10) (neg2 b37) (neg2 b40)
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  exact u8x8 (d11615 v h) (neg2 b71) b184 b254 b218 b148 b217 b16 b253

theorem d12019 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 74 ∨ v 2 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b76 : ¬ v 76 := u9x0 (d11928 v h) b82 (neg2 b75) (neg2 b6) (neg2 b3) b81 b73 (neg2 b25) (neg2 b232)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  exact u4x4 h.g30.c3838 (neg2 b212) b209 b210 b211

theorem d12020 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 212 ∨ ¬ v 35 ∨ v 74 ∨ ¬ v 84 ∨ ¬ v 11 ∨ ¬ v 6 ∨ v 210 ∨ ¬ v 3 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b13 : ¬ v 13 := u4x1 h.g1.c82 (neg2 b11) (neg2 b30) (neg2 b31)
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  exact u3x3 h.g30.c3835 (neg2 b211) (neg2 b84) b38

theorem d12021 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 74 ∨ ¬ v 84 ∨ ¬ v 11 ∨ v 2 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : v 35 := u7x0 (d12019 v h) b74 b2 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b159 : ¬ v 159 := u9x0 (d11896 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b17 : v 17 := u9x0 (d11932 v h) b114 b74 (neg2 b75) (neg2 b6) (neg2 b3) b33 b73 (neg2 b25)
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b76 : v 76 := u12x0 (d12020 v h) (neg2 b212) (neg2 b35) b74 (neg2 b84) (neg2 b11) (neg2 b6) b210 (neg2 b3) (neg2 b30) b73 (neg2 b25)
  have b82 : v 82 := u9x1 (d11928 v h) (neg2 b76) (neg2 b75) (neg2 b6) (neg2 b3) b81 b73 (neg2 b25) (neg2 b232)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b59 : ¬ v 59 := u4x3 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b124 : ¬ v 124 := u3x0 h.g23.c3274 (neg2 b94) b59
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  exact u2x2 h.g45.c6463 (neg2 b265) b127

theorem d12022 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 84 ∨ ¬ v 11 ∨ v 2 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b57 : v 57 := u9x0 (d12021 v h) b74 (neg2 b84) (neg2 b11) b2 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b76 : v 76 := u7x2 (d11907 v h) (neg2 b57) b74 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b82 : v 82 := u9x1 (d11928 v h) (neg2 b76) (neg2 b75) (neg2 b6) (neg2 b3) b81 b73 (neg2 b25) (neg2 b232)
  have b17 : ¬ v 17 := u9x0 (d11935 v h) (neg2 b76) (neg2 b57) (neg2 b58) (neg2 b75) b12 b137 (neg2 b30) (neg2 b25)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b18 : v 18 := u11x0 (d11941 v h) b265 (neg2 b76) b62 b119 b155 (neg2 b75) b12 b118 (neg2 b30) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b36 : v 36 := u5x0 h.g17.c2069 b37 (neg2 b82) b79 (neg2 b84)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b58)
  exact u5x5 h.g21.c3043 b60 b61 (neg2 b94) b79 b80

theorem d12023 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 11 ∨ v 2 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c61 (neg2 b11) (neg2 b25) (neg2 b30)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b74 : v 74 := u8x0 (d12022 v h) (neg2 b84) (neg2 b11) b2 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b61 : v 61 := u15x6 (d11834 v h) b2 (neg2 b84) b186 b150 b222 (neg2 b3) (neg2 b21) b223 (neg2 b107) (neg2 b6) (neg2 b18) (neg2 b102) (neg2 b19) b33
  exact u4x4 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58) (neg2 b61)

theorem d12024 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 116 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 113 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d12025 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 74 ∨ ¬ v 328 ∨ ¬ v 35 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 160 ∨ ¬ v 102 ∨ v 122 ∨ ¬ v 3 ∨ v 33 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : v 328 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b114 : v 114 := u9x1 (d11932 v h) b17 b74 (neg2 b75) (neg2 b6) (neg2 b3) b33 b73 (neg2 b25)
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b57 : v 57 := u3x2 h.g23.c3208 (neg2 b114) (neg2 b94)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b76 : v 76 := u7x2 (d11907 v h) (neg2 b57) b74 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b199 : ¬ v 199 := u3x1 h.g50.c6987 (neg2 b328) b59
  have b46 : v 46 := u5x2 h.g41.c5527 b12 b122 (neg2 b212) b62
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b41 : ¬ v 41 := u4x2 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b46)
  have b18 : v 18 := u11x0 (d11941 v h) b265 (neg2 b76) b62 b119 b155 (neg2 b75) b12 b118 (neg2 b30) (neg2 b25)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b34) (neg2 b35)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d12026 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 2 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b1 : ¬ v 1 := u4x0 h.g0.c61 (neg2 b11) (neg2 b25) (neg2 b30)
  have b84 : ¬ v 84 := u7x0 (d12023 v h) (neg2 b11) b2 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b35 : v 35 := u5x0 (d11883 v h) b84 (neg2 b107) b81 (neg2 b232)
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b74 : ¬ v 74 := u7x0 (d12024 v h) b116 (neg2 b75) (neg2 b6) (neg2 b3) b113 (neg2 b232)
  have b17 : v 17 := u15x0 (d12025 v h) b74 (neg2 b328) (neg2 b35) (neg2 b75) (neg2 b6) b160 (neg2 b102) b122 (neg2 b3) b33 (neg2 b30) b73 (neg2 b25) (neg2 b94)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b127 : ¬ v 127 := u6x1 (d11891 v h) b84 b125 (neg2 b107) b81 (neg2 b232)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b10 : ¬ v 10 := u8x0 (d12018 v h) (neg2 b37) b74 b2 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b8 : v 8 := u5x0 h.g12.c1255 b10 (neg2 b70) b79 b80
  have b20 : v 20 := u5x0 h.g13.c1493 b21 b78 (neg2 b75) b80
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d12027 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 2 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : ¬ v 11 := u6x0 (d12026 v h) b2 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b68 : ¬ v 68 := u3x1 h.g30.c3831 (neg2 b211) b11
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b72 : ¬ v 72 := u3x1 h.g30.c3832 (neg2 b211) b12
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b35 : v 35 := u7x0 (d12019 v h) b74 b2 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b17 : v 17 := u15x0 (d12025 v h) b74 (neg2 b328) (neg2 b35) (neg2 b75) (neg2 b6) b160 (neg2 b102) b122 (neg2 b3) b33 (neg2 b30) b73 (neg2 b25) (neg2 b94)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b76 : ¬ v 76 := u8x7 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b189 : ¬ v 189 := u3x1 h.g50.c6985 (neg2 b328) b57
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b1 : ¬ v 1 := u4x0 h.g0.c62 (neg2 b13) (neg2 b25) (neg2 b31)
  have b34 : ¬ v 34 := u4x0 h.g8.c682 (neg2 b37) (neg2 b58) (neg2 b61)
  have b225 : ¬ v 225 := u4x1 (d8250 v h) b1 b275 b274
  exact u5x5 h.g34.c4429 b2 b34 (neg2 b158) b189 b225

theorem d12028 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b11 : ¬ v 11 := u6x0 (d12026 v h) b2 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b68 : ¬ v 68 := u3x1 h.g30.c3831 (neg2 b211) b11
  have b74 : v 74 := u6x0 (d12027 v h) b2 (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b116 : v 116 := u7x1 (d12024 v h) (neg2 b74) (neg2 b75) (neg2 b6) (neg2 b3) b113 (neg2 b232)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  exact u15x15 (d11834 v h) b2 (neg2 b84) b186 b150 b222 (neg2 b3) b61 (neg2 b21) b223 (neg2 b107) (neg2 b6) (neg2 b18) (neg2 b102) (neg2 b19) b33

theorem d12029 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 21 ∨ ¬ v 74 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 33 ∨ v 105 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b40 : ¬ v 40 := u12x8 (d11819 v h) b1 b114 (neg2 b6) b66 b5 (neg2 b21) (neg2 b3) (neg2 b19) b33 b105 (neg2 b94)
  exact u7x7 (d11960 v h) b5 (neg2 b21) (neg2 b19) (neg2 b107) b40 b33 (neg2 b232)

theorem d12030 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 74 ∨ v 110 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 71 ∨ v 33 ∨ ¬ v 30 ∨ v 105 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b116 : v 116 := u7x1 (d12024 v h) (neg2 b74) (neg2 b75) (neg2 b6) (neg2 b3) b113 (neg2 b232)
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b102 : ¬ v 102 := u9x0 (d12029 v h) (neg2 b21) (neg2 b74) (neg2 b6) (neg2 b2) (neg2 b3) b33 b105 (neg2 b232)
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b111 : v 111 := u10x2 (d11930 v h) b107 (neg2 b75) b110 (neg2 b6) (neg2 b3) b113 (neg2 b30) b105 (neg2 b232)
  have b8 : v 8 := u3x2 h.g22.c3178 (neg2 b111) (neg2 b71)
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  exact u4x4 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19) (neg2 b20)

theorem d12031 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 21 ∨ ¬ v 59 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 1 ∨ ¬ v 3 ∨ v 33 ∨ v 105 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b40 : ¬ v 40 := u12x8 (d11819 v h) b1 b114 (neg2 b6) b66 b5 (neg2 b21) (neg2 b3) (neg2 b19) b33 b105 (neg2 b94)
  exact u11x11 (d11947 v h) (neg2 b35) b66 b1 b17 b57 (neg2 b19) (neg2 b59) (neg2 b74) b40 b33 (neg2 b94)

theorem d12032 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 67 ∨ v 112 ∨ v 110 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b111 : ¬ v 111 := u3x0 h.g22.c3177 (neg2 b67) b7
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d12033 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 69 ∨ v 112 ∨ v 110 ∨ ¬ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  have b109 : ¬ v 109 := u3x0 h.g22.c3162 (neg2 b69) b8
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d12034 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 68 ∨ v 57 ∨ ¬ v 59 ∨ v 17 ∨ ¬ v 19 ∨ ¬ v 74 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  exact u4x4 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59) (neg2 b61)

theorem d12035 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 8 ∨ ¬ v 101 ∨ ¬ v 59 ∨ v 112 ∨ ¬ v 74 ∨ v 110 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 33 ∨ ¬ v 30 ∨ v 105 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b67 : v 67 := u8x0 (d12034 v h) b68 b57 (neg2 b59) b17 (neg2 b19) (neg2 b74) (neg2 b94)
  have b115 : ¬ v 115 := u3x0 h.g23.c3210 (neg2 b67) b1
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b76 : ¬ v 76 := u5x3 (d10984 v h) b17 (neg2 b74) b115 b113
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b21 : ¬ v 21 := u10x1 (d12031 v h) b5 (neg2 b59) (neg2 b74) (neg2 b6) b1 (neg2 b3) b33 b105 (neg2 b232)
  have b40 : v 40 := u11x8 (d11947 v h) (neg2 b35) b66 b1 b17 b57 (neg2 b19) (neg2 b59) (neg2 b74) b33 (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b23 : v 23 := u5x3 h.g12.c1334 b17 b21 b66 b68
  have b64 : ¬ v 64 := u4x3 h.g8.c690 (neg2 b35) (neg2 b40) (neg2 b59)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  exact u5x5 h.g21.c2997 b60 b77 (neg2 b94) b63 b64

theorem d12036 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 115 ∨ ¬ v 69 ∨ ¬ v 59 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 1 ∨ v 12 ∨ ¬ v 3 ∨ v 33 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b21 : ¬ v 21 := u10x1 (d12031 v h) b5 (neg2 b59) (neg2 b74) (neg2 b6) b1 (neg2 b3) b33 b105 (neg2 b232)
  have b40 : v 40 := u11x8 (d11945 v h) (neg2 b115) (neg2 b35) b66 b1 b17 b57 (neg2 b19) (neg2 b59) b33 (neg2 b94)
  have b24 : v 24 := u5x4 h.g12.c1330 b17 b21 b66 b67
  exact u12x12 (d11805 v h) b67 (neg2 b6) b21 b114 (neg2 b24) b12 (neg2 b69) (neg2 b19) (neg2 b74) (neg2 b40) b73 (neg2 b94)

theorem d12037 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 6 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b2 : v 2 := u5x0 (d12028 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b75 : ¬ v 75 := u11x0 (d12030 v h) (neg2 b74) b110 (neg2 b6) (neg2 b2) (neg2 b3) (neg2 b71) b33 (neg2 b30) b105 (neg2 b232)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b102 : ¬ v 102 := u3x2 (d11765 v h) (neg2 b106) (neg2 b232)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b236 : ¬ v 236 := u2x0 h.g31.c3988 b93
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b20 : ¬ v 20 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19)
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b165 : ¬ v 165 := u3x0 h.g26.c3535 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b68 : v 68 := u14x0 (d12035 v h) (neg2 b8) (neg2 b101) (neg2 b59) b112 (neg2 b74) b110 (neg2 b6) (neg2 b2) (neg2 b3) b33 (neg2 b30) b105 (neg2 b232)
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b224 : ¬ v 224 := u3x0 h.g30.c3914 (neg2 b68) b1
  have b152 : ¬ v 152 := u3x0 h.g25.c3450 (neg2 b68) b1
  have b188 : ¬ v 188 := u3x0 h.g28.c3682 (neg2 b68) b1
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b5 : v 5 := u12x0 (d12036 v h) (neg2 b115) (neg2 b69) (neg2 b59) (neg2 b74) (neg2 b6) b1 b12 (neg2 b3) b33 b73 (neg2 b232)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b79 : v 79 := u4x0 (d7899 v h) b78 (neg2 b68) b7
  have b167 : ¬ v 167 := u3x0 h.g26.c3549 (neg2 b68) b7
  have b203 : ¬ v 203 := u3x0 h.g29.c3781 (neg2 b68) b7
  have b239 : ¬ v 239 := u3x0 h.g32.c4013 (neg2 b68) b7
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  exact u5x5 h.g38.c4826 b27 b35 b168 b204 b240

theorem d12038 (v : Nat → Prop) (h : Inputs v) : v 114 ∨ ¬ v 80 ∨ v 160 ∨ v 196 ∨ v 74 ∨ v 78 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 33 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : ¬ v 114 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b159 : ¬ v 159 := u9x0 (d11896 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b195 : ¬ v 195 := u9x0 (d11897 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b17 : v 17 := u9x0 (d11932 v h) b114 b74 (neg2 b75) (neg2 b6) (neg2 b3) b33 b73 (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  exact u3x3 h.g23.c3274 (neg2 b124) (neg2 b94) b59

theorem d12039 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 160 ∨ v 196 ∨ v 74 ∨ v 78 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 33 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b80 : v 80 := u4x0 (d7898 v h) b78 b79 b7
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b64 : ¬ v 64 := u4x3 h.g2.c181 (neg2 b2) (neg2 b15) (neg2 b58)
  have b114 : v 114 := u13x0 (d12038 v h) (neg2 b80) b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  have b57 : v 57 := u3x2 h.g23.c3208 (neg2 b114) (neg2 b94)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  exact u5x5 h.g21.c2907 b59 b73 b74 b63 b64

theorem d12040 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 6 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u6x0 (d12037 v h) (neg2 b6) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b2 : v 2 := u5x0 (d12028 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b76 : v 76 := u7x2 (d11907 v h) (neg2 b57) b74 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b82 : v 82 := u9x1 (d11928 v h) (neg2 b76) (neg2 b75) (neg2 b6) (neg2 b3) b81 b73 (neg2 b25) (neg2 b232)
  have b17 : ¬ v 17 := u9x0 (d11935 v h) (neg2 b76) (neg2 b57) (neg2 b58) (neg2 b75) b12 b137 (neg2 b30) (neg2 b25)
  have b114 : v 114 := u5x2 (d11743 v h) b17 (neg2 b75) b113 (neg2 b76)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b186 : ¬ v 186 := u3x0 h.g28.c3670 (neg2 b82) b33
  have b150 : ¬ v 150 := u3x0 h.g25.c3438 (neg2 b82) b33
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b66 : ¬ v 66 := u3x1 h.g23.c3202 (neg2 b114) b1
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b18 : v 18 := u11x0 (d11941 v h) b265 (neg2 b76) b62 b119 b155 (neg2 b75) b12 b118 (neg2 b30) (neg2 b25)
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  exact u7x7 (d9480 v h) (neg2 b21) (neg2 b34) b153 (neg2 b18) b189 b225 (neg2 b2)

theorem d12041 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 59 ∨ ¬ v 6 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u6x0 (d12037 v h) (neg2 b6) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b57 : ¬ v 57 := u6x0 (d12040 v h) (neg2 b6) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b17 : v 17 := u9x0 (d11932 v h) b114 b74 (neg2 b75) (neg2 b6) (neg2 b3) b33 b73 (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b159 : ¬ v 159 := u9x0 (d11896 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b2 : v 2 := u5x0 (d12028 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b7 : v 7 := u12x0 (d12039 v h) b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b204 : ¬ v 204 := u3x1 h.g50.c6988 (neg2 b328) b60
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b35 : v 35 := u5x1 h.g38.c4837 b27 (neg2 b163) b204 b59
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b40 : v 40 := u13x8 (d11934 v h) b114 b74 b59 (neg2 b35) (neg2 b75) b79 (neg2 b6) (neg2 b3) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b76 : ¬ v 76 := u3x1 h.g26.c3518 (neg2 b162) b19
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b84 : ¬ v 84 := u8x1 (d11892 v h) (neg2 b35) (neg2 b5) b79 b78 b12 (neg2 b6) (neg2 b40)
  exact u11x11 (d11895 v h) b84 (neg2 b5) b27 b12 b197 b161 b125 (neg2 b107) (neg2 b40) b81 (neg2 b232)

theorem d12042 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 6 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u6x0 (d12037 v h) (neg2 b6) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b57 : ¬ v 57 := u6x0 (d12040 v h) (neg2 b6) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b17 : v 17 := u9x0 (d11932 v h) b114 b74 (neg2 b75) (neg2 b6) (neg2 b3) b33 b73 (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b2 : v 2 := u5x0 (d12028 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b80 : ¬ v 80 := u13x1 (d12038 v h) b114 b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b7 : v 7 := u12x0 (d12039 v h) b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b124 : ¬ v 124 := u3x0 h.g23.c3274 (neg2 b94) b59
  have b265 : v 265 := u7x0 (d12041 v h) b59 (neg2 b6) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b76 : ¬ v 76 := u3x1 h.g24.c3286 (neg2 b126) b19
  have b69 : ¬ v 69 := u5x1 h.g11.c1240 b8 b12 (neg2 b71) b80
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b20 : v 20 := u5x0 h.g13.c1493 b21 b78 (neg2 b75) b80
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  exact u5x5 h.g12.c1376 b18 b69 b22 (neg2 b75) b72

theorem d12043 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u5x0 (d12028 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b74 : ¬ v 74 := u6x0 (d12037 v h) (neg2 b6) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b7 : v 7 := u12x0 (d12039 v h) b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b57 : ¬ v 57 := u6x0 (d12040 v h) (neg2 b6) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b159 : ¬ v 159 := u9x0 (d11896 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b17 : v 17 := u9x0 (d11932 v h) b114 b74 (neg2 b75) (neg2 b6) (neg2 b3) b33 b73 (neg2 b25)
  have b80 : ¬ v 80 := u13x1 (d12038 v h) b114 b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b61 : v 61 := u5x1 h.g21.c3043 b60 (neg2 b94) b79 b80
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b9 : ¬ v 9 := u4x1 h.g2.c178 (neg2 b2) (neg2 b58) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b59 : v 59 := u6x0 (d12042 v h) (neg2 b6) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b5 : ¬ v 5 := u4x1 h.g2.c176 (neg2 b2) (neg2 b58) (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b8 : v 8 := u5x0 h.g12.c1255 b10 (neg2 b70) b79 b80
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b21 : v 21 := u5x1 h.g13.c1493 b20 b78 (neg2 b75) b80
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b18 : ¬ v 18 := u4x0 h.g5.c486 (neg2 b21) (neg2 b58) (neg2 b61)
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b204 : ¬ v 204 := u3x1 h.g50.c6988 (neg2 b328) b60
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b283 : ¬ v 283 := u3x0 h.g47.c6616 (neg2 b212) b22
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b269 : v 269 := u5x3 (d10668 v h) b267 b20 b265 b271
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b337 : ¬ v 337 := u3x0 h.g51.c7063 (neg2 b132) b20
  have b365 : ¬ v 365 := u3x0 h.g54.c7295 (neg2 b132) b20
  have b230 : ¬ v 230 := u12x0 (d10009 v h) b283 b367 b339 b365 b337 b281 b282 b338 b366 b74 b18
  have b76 : ¬ v 76 := u3x1 h.g26.c3518 (neg2 b162) b19
  have b122 : v 122 := u5x1 h.g41.c5507 b12 b158 (neg2 b212) b230
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b26 : v 26 := u3x2 h.g45.c6498 (neg2 b269) (neg2 b122)
  exact u4x4 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26) (neg2 b31)

theorem d12045 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 34 ∨ ¬ v 35 ∨ ¬ v 19 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 72 ∨ v 70 ∨ v 1 ∨ v 113 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b37 : v 37 := u5x1 h.g16.c1900 b34 b70 (neg2 b83) b72
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d12046 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 209 ∨ v 245 ∨ ¬ v 76 ∨ v 6 ∨ v 12 ∨ ¬ v 71 ∨ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b140 : v 140 := u8x1 (d11143 v h) (neg2 b71) b245 b209 b211 b247 b176 b12
  exact u4x4 h.g24.c3374 (neg2 b140) b137 b138 b139

theorem d12047 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 189 ∨ v 153 ∨ v 61 ∨ ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 h.g0.c44 (neg2 b11) (neg2 b19) (neg2 b22)
  have b9 : ¬ v 9 := u4x0 h.g0.c51 (neg2 b11) (neg2 b21) (neg2 b22)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b37 : v 37 := u5x1 h.g39.c5154 b9 b153 b189 b61
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d12048 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b33 : ¬ v 33 := u5x0 (d11791 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b71 : v 71 := u5x0 (d12002 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b3 : v 3 := u5x0 (d12017 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b2 : v 2 := u5x0 (d12028 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b6 : ¬ v 6 := u5x0 (d12043 v h) (neg2 b30) b73 (neg2 b25) (neg2 b232)
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b76 : v 76 := u5x4 h.g10.c1132 b6 b73 b12 (neg2 b71)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b22 : v 22 := u8x0 (d12046 v h) b209 b245 (neg2 b76) b6 b12 (neg2 b71) b137
  have b17 : ¬ v 17 := u4x0 h.g4.c369 (neg2 b22) (neg2 b25) (neg2 b30)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b11 : ¬ v 11 := u7x0 (d12047 v h) b189 b153 b61 (neg2 b21) (neg2 b22) (neg2 b19)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b35 : ¬ v 35 := u4x2 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b38)
  have b37 : ¬ v 37 := u4x2 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b38)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  exact u4x4 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b19) (neg2 b21)

theorem d12049 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 29 ∨ v 61 ∨ ¬ v 27 ∨ v 72 ∨ ¬ v 59 ∨ v 70 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b63 : v 63 := u5x3 h.g20.c2887 b58 b61 (neg2 b94) b72
  have b31 : v 31 := u5x3 h.g14.c1659 b26 b29 b70 b72
  exact u4x4 h.g7.c605 (neg2 b27) (neg2 b31) (neg2 b59) (neg2 b63)

theorem d12050 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 76 ∨ v 12 ∨ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b75 : ¬ v 75 := u5x1 (d11505 v h) b17 b113 (neg2 b74) (neg2 b76)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b16 : v 16 := u5x4 h.g11.c1158 b6 (neg2 b69) b12 b75
  have b72 : ¬ v 72 := u5x4 h.g10.c1130 b6 b73 b12 b75
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b27 : v 27 := u5x0 h.g14.c1700 b73 b30 b75 b32
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b64 : v 64 := u5x4 h.g20.c2802 b57 b61 (neg2 b94) b67
  have b5 : ¬ v 5 := u8x0 (d12049 v h) b29 b61 (neg2 b27) b72 (neg2 b59) b70 (neg2 b94)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b40 : ¬ v 40 := u4x1 h.g8.c690 (neg2 b35) (neg2 b59) (neg2 b64)
  exact u11x11 (d11947 v h) (neg2 b35) b66 b1 b17 b57 (neg2 b19) (neg2 b59) (neg2 b74) b40 b33 (neg2 b94)

theorem d12051 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 27 ∨ v 12 ∨ ¬ v 69 ∨ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b16 : v 16 := u5x4 h.g11.c1158 b6 (neg2 b69) b12 b75
  have b32 : v 32 := u5x4 h.g14.c1700 b27 b73 b30 b75
  exact u4x4 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25) (neg2 b32)

theorem d12053 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 249 ∨ ¬ v 17 ∨ ¬ v 76 ∨ v 102 ∨ v 105 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  exact u9x9 (d11673 v h) b102 b215 b179 b251 b143 b23 b14 b249 b105

theorem d12054 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 12 ∨ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b17 : v 17 := u7x0 (d12050 v h) (neg2 b76) b12 b6 b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b75 : v 75 := u8x0 (d12051 v h) b27 b12 (neg2 b69) b6 b30 b73 (neg2 b25)
  have b31 : ¬ v 31 := u7x0 (d12053 v h) b249 (neg2 b17) (neg2 b76) b102 b105 (neg2 b25)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b145 : ¬ v 145 := u3x0 h.g25.c3402 (neg2 b69) b16
  have b217 : ¬ v 217 := u3x0 h.g30.c3866 (neg2 b69) b16
  have b181 : ¬ v 181 := u3x0 h.g27.c3634 (neg2 b69) b16
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d12055 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 255 ∨ v 253 ∨ ¬ v 27 ∨ v 145 ∨ ¬ v 75 ∨ ¬ v 19 ∨ ¬ v 74 ∨ ¬ v 69 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b145 : ¬ v 145 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b24 : ¬ v 24 := u4x1 h.g4.c382 (neg2 b19) (neg2 b27) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b217 : ¬ v 217 := u3x0 h.g30.c3866 (neg2 b69) b16
  have b181 : ¬ v 181 := u3x0 h.g27.c3634 (neg2 b69) b16
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d12056 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b76 : ¬ v 76 := u6x0 (d12054 v h) b12 b6 b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b14 : v 14 := u5x3 h.g11.c1162 b6 (neg2 b69) b12 b76
  have b75 : v 75 := u5x3 h.g10.c1129 b6 b73 b12 b76
  have b71 : ¬ v 71 := u5x3 h.g11.c1159 b6 (neg2 b69) b12 b76
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b27 : v 27 := u5x0 h.g15.c1704 b73 b30 b31 b76
  have b17 : ¬ v 17 := u4x0 h.g4.c366 (neg2 b19) (neg2 b25) (neg2 b27)
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b63 : v 63 := u5x3 h.g20.c2806 b57 b61 (neg2 b94) b68
  have b95 : ¬ v 95 := u5x3 h.g20.c2803 b57 b61 (neg2 b94) b68
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b32 : ¬ v 32 := u10x0 (d12055 v h) b255 b253 (neg2 b27) b145 (neg2 b75) (neg2 b19) (neg2 b74) (neg2 b69) (neg2 b25)
  have b26 : v 26 := u5x0 h.g14.c1673 b29 b30 b71 b32
  have b35 : v 35 := u8x7 (d11442 v h) (neg2 b19) (neg2 b21) (neg2 b27) b32 b30 (neg2 b74) b31
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b39 : ¬ v 39 := u4x1 h.g8.c689 (neg2 b35) (neg2 b59) (neg2 b63)
  exact u5x5 h.g16.c1904 b34 b37 b70 b39 (neg2 b84)

theorem d12058 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 31 ∨ v 33 ∨ v 32 ∨ v 57 ∨ v 17 ∨ ¬ v 27 ∨ ¬ v 59 ∨ ¬ v 74 ∨ ¬ v 2 ∨ v 30 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b35 : v 35 := u8x7 (d11442 v h) (neg2 b19) (neg2 b21) (neg2 b27) b32 b30 (neg2 b74) b31
  have b26 : v 26 := u5x0 h.g14.c1679 b29 b30 b31 b32
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b58 : ¬ v 58 := u4x2 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b59)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b40 : v 40 := u11x8 (d11947 v h) (neg2 b35) b66 b1 b17 b57 (neg2 b19) (neg2 b59) (neg2 b74) b33 (neg2 b94)
  have b64 : ¬ v 64 := u4x3 h.g8.c690 (neg2 b35) (neg2 b40) (neg2 b59)
  have b63 : v 63 := u5x3 h.g21.c2889 b58 b61 (neg2 b94) b64
  have b67 : v 67 := u5x3 h.g20.c2793 b57 b61 b66 b64
  have b39 : ¬ v 39 := u4x1 h.g8.c689 (neg2 b35) (neg2 b59) (neg2 b63)
  have b115 : ¬ v 115 := u3x0 h.g23.c3210 (neg2 b67) b1
  have b68 : v 68 := u5x4 h.g15.c1822 b33 b37 b66 b39
  exact u4x4 (d8545 v h) b1 (neg2 b68) b114 b115

theorem d12059 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 21 ∨ v 33 ∨ v 57 ∨ v 17 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 1 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b40 : v 40 := u11x8 (d11947 v h) (neg2 b35) b66 b1 b17 b57 (neg2 b19) (neg2 b59) (neg2 b74) b33 (neg2 b94)
  have b24 : ¬ v 24 := u4x1 h.g4.c410 (neg2 b19) (neg2 b35) (neg2 b40)
  have b64 : ¬ v 64 := u4x3 h.g8.c690 (neg2 b35) (neg2 b40) (neg2 b59)
  have b23 : v 23 := u5x3 h.g12.c1336 b17 b21 b66 b24
  have b37 : v 37 := u10x1 (d11825 v h) b17 (neg2 b35) b66 b1 b21 b24 (neg2 b19) (neg2 b74) b33
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59)
  exact u5x5 h.g20.c2808 b57 b61 (neg2 b94) b63 b64

theorem d12060 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 61 ∨ v 21 ∨ v 57 ∨ v 17 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 1 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b68 : v 68 := u5x4 h.g20.c2806 b57 b61 (neg2 b94) b63
  have b64 : v 64 := u5x4 h.g20.c2808 b57 b61 (neg2 b94) b63
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  exact u5x5 h.g12.c1339 b17 b21 (neg2 b74) b67 b24

theorem d12062 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 33 ∨ v 32 ∨ v 57 ∨ v 17 ∨ ¬ v 27 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 70 ∨ v 30 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b21 : ¬ v 21 := u12x0 (d12058 v h) b31 b33 b32 b57 b17 (neg2 b27) (neg2 b59) (neg2 b74) (neg2 b2) b30 (neg2 b232)
  have b5 : v 5 := u9x0 (d12059 v h) b21 b33 b57 b17 (neg2 b59) (neg2 b74) b1 (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b29 : v 29 := u5x1 h.g14.c1661 b26 b70 b31 b32
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b63 : v 63 := u10x0 (d12060 v h) b61 b21 b57 b17 (neg2 b19) (neg2 b59) (neg2 b74) b1 (neg2 b94)
  have b23 : ¬ v 23 := u4x1 h.g5.c493 (neg2 b19) (neg2 b59) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c185 (neg2 b5) (neg2 b59) (neg2 b63)
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b68 : v 68 := u5x4 h.g12.c1343 b17 b21 (neg2 b74) b23
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b180 : v 180 := u6x2 (d8401 v h) (neg2 b68) b214 b250 b13 b249
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  exact u4x4 h.g27.c3631 (neg2 b180) b177 b178 b179

theorem d12063 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 72 ∨ v 23 ∨ v 33 ∨ v 57 ∨ v 17 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 70 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b5 : v 5 := u9x0 (d12059 v h) b21 b33 b57 b17 (neg2 b59) (neg2 b74) b1 (neg2 b232)
  have b18 : v 18 := u5x0 h.g12.c1415 b21 b70 b23 b72
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d12064 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 32 ∨ ¬ v 27 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 70 ∨ v 30 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x0 h.g4.c366 (neg2 b19) (neg2 b25) (neg2 b27)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b31 : v 31 := u11x0 (d12062 v h) b33 b32 b57 b17 (neg2 b27) (neg2 b59) (neg2 b74) b70 b30 (neg2 b232)
  have b23 : ¬ v 23 := u4x1 h.g4.c381 (neg2 b19) (neg2 b27) (neg2 b31)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b63 : ¬ v 63 := u4x3 h.g7.c605 (neg2 b27) (neg2 b31) (neg2 b59)
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b72 : ¬ v 72 := u8x0 (d11678 v h) (neg2 b69) b250 b142 b214 b178 b14 b249
  have b21 : v 21 := u10x0 (d12063 v h) b72 b23 b33 b57 b17 (neg2 b59) (neg2 b74) b70 (neg2 b232)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b64 : v 64 := u5x4 h.g20.c2808 b57 b61 (neg2 b94) b63
  have b5 : ¬ v 5 := u8x0 (d12049 v h) b29 b61 (neg2 b27) b72 (neg2 b59) b70 (neg2 b94)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b40 : v 40 := u11x8 (d11947 v h) (neg2 b35) b66 b1 b17 b57 (neg2 b19) (neg2 b59) (neg2 b74) b33 (neg2 b94)
  exact u4x4 h.g8.c690 (neg2 b35) (neg2 b40) (neg2 b59) (neg2 b64)

theorem d12065 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 27 ∨ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b17 : ¬ v 17 := u4x0 h.g4.c366 (neg2 b19) (neg2 b25) (neg2 b27)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b12 : v 12 := u5x0 (d12056 v h) b6 b73 (neg2 b25) (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b33 : v 33 := u9x0 (d12064 v h) b32 (neg2 b27) (neg2 b59) (neg2 b74) b70 b30 (neg2 b25) (neg2 b232)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b75 : ¬ v 75 := u5x1 (d11505 v h) b17 b113 (neg2 b74) (neg2 b76)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b84 : ¬ v 84 := u5x4 h.g16.c1943 b35 b73 b38 b75
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b31 : v 31 := u8x6 (d11442 v h) (neg2 b19) (neg2 b21) (neg2 b27) b32 b30 (neg2 b74) b35
  have b96 : ¬ v 96 := u5x4 h.g20.c2801 b57 b61 (neg2 b94) b67
  have b72 : v 72 := u8x4 (d12049 v h) (neg2 b5) b29 b61 (neg2 b27) (neg2 b59) b70 (neg2 b94)
  have b23 : ¬ v 23 := u4x1 h.g4.c381 (neg2 b19) (neg2 b27) (neg2 b31)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  exact u9x9 (d11673 v h) b102 b215 b179 b251 b143 b23 b14 b249 b105

theorem d12067 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 32 ∨ ¬ v 27 ∨ v 102 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b24 : ¬ v 24 := u4x1 h.g4.c382 (neg2 b19) (neg2 b27) (neg2 b32)
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b17 : ¬ v 17 := u4x0 h.g4.c366 (neg2 b19) (neg2 b25) (neg2 b27)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b115 : ¬ v 115 := u3x0 h.g23.c3210 (neg2 b67) b1
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b76 : ¬ v 76 := u5x3 (d10984 v h) b17 (neg2 b74) b115 b113
  have b5 : ¬ v 5 := u4x0 h.g0.c74 (neg2 b15) (neg2 b27) (neg2 b32)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b40 : v 40 := u11x8 (d11947 v h) (neg2 b35) b66 b1 b17 b57 (neg2 b19) (neg2 b59) (neg2 b74) b33 (neg2 b94)
  exact u4x4 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35) (neg2 b40)

theorem d12068 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b17 : ¬ v 17 := u4x0 h.g4.c366 (neg2 b19) (neg2 b25) (neg2 b27)
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b32 : v 32 := u6x0 (d12065 v h) (neg2 b27) b6 b73 (neg2 b25) (neg2 b232)
  have b24 : ¬ v 24 := u4x1 h.g4.c382 (neg2 b19) (neg2 b27) (neg2 b32)
  have b64 : ¬ v 64 := u4x3 h.g7.c606 (neg2 b27) (neg2 b32) (neg2 b59)
  have b67 : ¬ v 67 := u7x0 (d12067 v h) (neg2 b32) (neg2 b27) b102 b73 (neg2 b25) (neg2 b232)
  have b21 : v 21 := u5x1 h.g12.c1339 b17 (neg2 b74) b67 b24
  have b61 : v 61 := u5x1 h.g20.c2802 b57 (neg2 b94) b67 b64
  exact u4x4 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59) (neg2 b61)

theorem d12069 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 21 ∨ v 57 ∨ v 17 ∨ v 27 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 1 ∨ v 30 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b68 : v 68 := u8x1 (d12034 v h) b67 b57 (neg2 b59) b17 (neg2 b19) (neg2 b74) (neg2 b94)
  have b76 : ¬ v 76 := u5x4 h.g12.c1338 b17 b21 (neg2 b74) b67
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  exact u3x3 h.g23.c3212 (neg2 b115) (neg2 b75) b17

theorem d12070 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 57 ∨ v 17 ∨ v 27 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 1 ∨ v 113 ∨ v 30 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b67 : v 67 := u12x0 (d12069 v h) b21 b57 b17 b27 (neg2 b19) (neg2 b59) (neg2 b74) b1 b30 b73 (neg2 b94)
  have b115 : ¬ v 115 := u3x0 h.g23.c3210 (neg2 b67) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b76 : ¬ v 76 := u5x3 (d10984 v h) b17 (neg2 b74) b115 b113
  have b75 : ¬ v 75 := u5x3 h.g12.c1340 b17 b21 (neg2 b74) b68
  exact u5x5 h.g14.c1698 b27 b73 b30 b75 b76

theorem d12071 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 16 ∨ ¬ v 32 ∨ v 61 ∨ v 57 ∨ v 17 ∨ v 78 ∨ v 27 ∨ ¬ v 12 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 1 ∨ v 112 ∨ v 113 ∨ ¬ v 69 ∨ v 30 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b115 : ¬ v 115 := u3x0 h.g23.c3210 (neg2 b67) b1
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b76 : ¬ v 76 := u5x3 (d10984 v h) b17 (neg2 b74) b115 b113
  have b63 : v 63 := u5x3 h.g20.c2806 b57 b61 (neg2 b94) b68
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b64 : ¬ v 64 := u4x3 h.g7.c616 (neg2 b31) (neg2 b32) (neg2 b63)
  have b60 : v 60 := u5x0 h.g21.c3036 b61 b78 b79 b64
  have b8 : v 8 := u5x0 h.g11.c1221 (neg2 b69) b78 b79 b16
  have b5 : ¬ v 5 := u4x0 h.g2.c182 (neg2 b7) (neg2 b59) (neg2 b60)
  have b11 : ¬ v 11 := u4x1 h.g0.c20 (neg2 b7) (neg2 b8) (neg2 b12)
  exact u4x4 (d7892 v h) b76 (neg2 b67) b11 b5

theorem d12072 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 80 ∨ v 75 ∨ ¬ v 83 ∨ ¬ v 64 ∨ ¬ v 68 ∨ v 67 ∨ ¬ v 21 ∨ v 78 ∨ ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 59 ∨ v 70 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b40 : ¬ v 40 := u4x1 h.g8.c690 (neg2 b35) (neg2 b59) (neg2 b64)
  have b36 : v 36 := u5x0 h.g17.c2062 b37 b78 (neg2 b83) b80
  have b33 : v 33 := u5x0 h.g15.c1818 b37 b66 b67 b40
  have b34 : v 34 := u5x0 h.g16.c1902 b37 b70 (neg2 b83) b40
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b33) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b13 : v 13 := u4x1 (d7905 v h) b78 b7 (neg2 b68)
  exact u4x4 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12) (neg2 b14)

theorem d12073 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 11 ∨ ¬ v 72 ∨ ¬ v 5 ∨ v 249 ∨ ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 74 ∨ ¬ v 69 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b23 : ¬ v 23 := u4x3 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19)
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  have b214 : ¬ v 214 := u3x0 h.g30.c3854 (neg2 b94) b63
  have b142 : ¬ v 142 := u3x0 h.g25.c3390 (neg2 b94) b63
  have b178 : ¬ v 178 := u3x0 h.g27.c3622 (neg2 b94) b63
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  exact u8x8 (d11678 v h) (neg2 b72) (neg2 b69) b250 b142 b214 b178 b14 b249

theorem d12074 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 15 ∨ ¬ v 5 ∨ v 80 ∨ v 251 ∨ ¬ v 68 ∨ v 61 ∨ v 78 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 74 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  have b215 : ¬ v 215 := u3x0 h.g30.c3856 (neg2 b68) b13
  have b7 : v 7 := u4x1 (d7906 v h) b78 b15 b13
  have b23 : v 23 := u6x5 (d11585 v h) (neg2 b74) b13 b215 b179 b251
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  exact u5x5 h.g21.c3049 b60 b61 (neg2 b94) b63 b80

theorem d12075 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 57 ∨ v 17 ∨ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b27 : ¬ v 27 := u5x0 (d12068 v h) b6 b73 (neg2 b25) (neg2 b232)
  have b21 : v 21 := u12x0 (d12070 v h) b57 b17 b27 (neg2 b19) (neg2 b59) (neg2 b74) b1 b113 b30 b73 (neg2 b94)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b12 : v 12 := u5x0 (d12056 v h) b6 b73 (neg2 b25) (neg2 b232)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b217 : ¬ v 217 := u3x0 h.g30.c3866 (neg2 b69) b16
  have b181 : ¬ v 181 := u3x0 h.g27.c3634 (neg2 b69) b16
  have b67 : ¬ v 67 := u18x0 (d12071 v h) b16 (neg2 b32) b61 b57 b17 b78 b27 (neg2 b12) (neg2 b59) (neg2 b74) b1 b112 b113 (neg2 b69) b30 b73 (neg2 b94)
  have b68 : v 68 := u8x1 (d12034 v h) b67 b57 (neg2 b59) b17 (neg2 b19) (neg2 b74) (neg2 b94)
  have b64 : v 64 := u5x4 h.g20.c2802 b57 b61 (neg2 b94) b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2801 b57 b61 (neg2 b94) b67
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b80 : ¬ v 80 := u5x4 h.g14.c1699 b27 b73 b30 b75
  have b5 : v 5 := u14x0 (d12072 v h) b80 b75 (neg2 b83) (neg2 b64) (neg2 b68) b67 (neg2 b21) b78 (neg2 b12) (neg2 b19) (neg2 b59) b70 (neg2 b232)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b71 : ¬ v 71 := u9x0 (d11790 v h) b148 b182 b254 b218 b217 b181 b16 b253
  have b72 : v 72 := u5x4 h.g20.c2881 b58 b61 (neg2 b94) b71
  have b13 : v 13 := u12x0 (d12074 v h) b15 (neg2 b5) b80 b251 (neg2 b68) b61 b78 (neg2 b19) (neg2 b59) (neg2 b74) (neg2 b94)
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b11 : ¬ v 11 := u11x1 (d12073 v h) (neg2 b13) (neg2 b72) (neg2 b5) b249 (neg2 b12) (neg2 b19) (neg2 b59) (neg2 b74) (neg2 b69) (neg2 b94)
  have b60 : v 60 := u5x0 h.g21.c3049 b61 (neg2 b94) b63 b80
  have b211 : ¬ v 211 := u3x0 h.g30.c3831 (neg2 b68) b11
  have b175 : ¬ v 175 := u3x0 h.g27.c3599 (neg2 b68) b11
  have b7 : ¬ v 7 := u4x1 h.g2.c182 (neg2 b5) (neg2 b59) (neg2 b60)
  have b79 : ¬ v 79 := u6x0 (d7684 v h) b211 b247 b175 b30 b11
  exact u4x4 (d7899 v h) b79 b78 (neg2 b68) b7

theorem d12076 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 17 ∨ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b27 : ¬ v 27 := u5x0 (d12068 v h) b6 b73 (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b12 : v 12 := u5x0 (d12056 v h) b6 b73 (neg2 b25) (neg2 b232)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b21 : v 21 := u12x0 (d12070 v h) b57 b17 b27 (neg2 b19) (neg2 b59) (neg2 b74) b1 b113 b30 b73 (neg2 b94)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b32 : ¬ v 32 := u7x0 (d12075 v h) b57 b17 b6 b73 (neg2 b25) (neg2 b232)
  have b75 : v 75 := u5x3 h.g14.c1700 b27 b73 b30 b32
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  have b79 : ¬ v 79 := u5x3 h.g15.c1703 b27 b73 b30 b32
  have b76 : ¬ v 76 := u5x4 (d11505 v h) b17 (neg2 b75) b113 (neg2 b74)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b67 : v 67 := u8x0 (d12034 v h) b68 b57 (neg2 b59) b17 (neg2 b19) (neg2 b74) (neg2 b94)
  have b63 : v 63 := u5x3 h.g20.c2806 b57 b61 (neg2 b94) b68
  have b95 : ¬ v 95 := u5x3 h.g20.c2803 b57 b61 (neg2 b94) b68
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b8 : v 8 := u3x2 h.g22.c3162 (neg2 b109) (neg2 b69)
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b11 : ¬ v 11 := u4x1 h.g0.c20 (neg2 b7) (neg2 b8) (neg2 b12)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b58 : ¬ v 58 := u4x2 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b63)
  have b5 : v 5 := u4x3 (d7892 v h) b76 (neg2 b67) b11
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b155 : ¬ v 155 := u3x0 h.g25.c3473 (neg2 b94) b58
  have b191 : ¬ v 191 := u3x0 h.g28.c3705 (neg2 b94) b58
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b35 : ¬ v 35 := u4x0 h.g8.c689 (neg2 b39) (neg2 b59) (neg2 b63)
  have b34 : ¬ v 34 := u4x2 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b39)
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  exact u5x5 h.g37.c4745 b6 b35 b158 b194 b230

theorem d12077 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 61 ∨ ¬ v 57 ∨ v 17 ∨ v 110 ∨ v 27 ∨ ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 1 ∨ v 112 ∨ v 113 ∨ ¬ v 69 ∨ v 30 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b115 : ¬ v 115 := u3x0 h.g23.c3210 (neg2 b67) b1
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b76 : ¬ v 76 := u5x3 (d10984 v h) b17 (neg2 b74) b115 b113
  have b75 : v 75 := u5x3 h.g14.c1698 b27 b73 b30 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b8 : v 8 := u3x2 h.g22.c3162 (neg2 b109) (neg2 b69)
  have b11 : ¬ v 11 := u4x1 h.g0.c20 (neg2 b7) (neg2 b8) (neg2 b12)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b5 : v 5 := u4x3 (d7892 v h) b76 (neg2 b67) b11
  have b64 : v 64 := u5x4 h.g21.c3045 b60 b61 (neg2 b94) b79
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  exact u4x4 (d10805 v h) b24 (neg2 b74) (neg2 b75) b15

theorem d12078 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 60 ∨ ¬ v 5 ∨ v 61 ∨ v 17 ∨ v 27 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 113 ∨ v 30 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b76 : ¬ v 76 := u5x4 (d11505 v h) b17 (neg2 b75) b113 (neg2 b74)
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b64 : v 64 := u5x4 h.g21.c3045 b60 b61 (neg2 b94) b79
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  exact u4x4 (d10805 v h) b24 (neg2 b74) (neg2 b75) b15

theorem d12079 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 5 ∨ v 61 ∨ ¬ v 57 ∨ v 17 ∨ v 27 ∨ ¬ v 19 ∨ v 102 ∨ v 30 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b75 : ¬ v 75 := u13x0 (d12078 v h) b60 (neg2 b5) b61 b17 b27 (neg2 b19) (neg2 b59) (neg2 b74) b113 b30 b73 (neg2 b94)
  have b76 : v 76 := u5x4 h.g14.c1698 b27 b73 b30 b75
  have b80 : ¬ v 80 := u5x4 h.g14.c1699 b27 b73 b30 b75
  have b63 : v 63 := u5x3 h.g21.c3049 b60 b61 (neg2 b94) b80
  have b23 : ¬ v 23 := u4x1 h.g5.c493 (neg2 b19) (neg2 b59) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  exact u9x9 (d11673 v h) b102 b215 b179 b251 b143 b23 b14 b249 b105

theorem d12080 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 61 ∨ ¬ v 57 ∨ v 17 ∨ v 110 ∨ v 27 ∨ ¬ v 19 ∨ v 102 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b60 : v 60 := u11x0 (d12079 v h) (neg2 b5) b61 (neg2 b57) b17 b27 (neg2 b19) b102 b30 b73 (neg2 b94)
  have b8 : ¬ v 8 := u4x1 h.g4.c339 (neg2 b3) (neg2 b57) (neg2 b60)
  have b109 : ¬ v 109 := u3x0 h.g22.c3162 (neg2 b69) b8
  have b71 : ¬ v 71 := u5x4 (d12033 v h) b8 (neg2 b69) b112 b110
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b64 : v 64 := u5x4 h.g20.c2883 b58 b61 (neg2 b94) b71
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  exact u5x5 h.g15.c1703 b27 b73 b30 (neg2 b79) b32

theorem d12081 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 35 ∨ ¬ v 57 ∨ v 17 ∨ v 110 ∨ v 27 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 112 ∨ v 113 ∨ ¬ v 69 ∨ v 30 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g4.c339 (neg2 b3) (neg2 b57) (neg2 b60)
  have b36 : ¬ v 36 := u4x1 h.g8.c686 (neg2 b35) (neg2 b59) (neg2 b60)
  have b109 : ¬ v 109 := u3x0 h.g22.c3162 (neg2 b69) b8
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b83 : ¬ v 83 := u3x1 h.g22.c3180 (neg2 b111) b36
  have b76 : v 76 := u5x4 h.g14.c1701 b27 b73 b30 (neg2 b79)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  exact u5x5 (d10984 v h) b17 (neg2 b74) b115 (neg2 b76) b113

theorem d12082 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 60 ∨ v 61 ∨ ¬ v 57 ∨ v 27 ∨ ¬ v 19 ∨ v 102 ∨ v 30 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b76 : v 76 := u5x4 h.g14.c1701 b27 b73 b30 (neg2 b79)
  have b80 : ¬ v 80 := u5x4 h.g14.c1702 b27 b73 b30 (neg2 b79)
  have b63 : v 63 := u5x3 h.g21.c3049 b60 b61 (neg2 b94) b80
  have b23 : ¬ v 23 := u4x1 h.g5.c493 (neg2 b19) (neg2 b59) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b249 : ¬ v 249 := u3x0 h.g32.c4073 (neg2 b69) b14
  exact u9x9 (d11673 v h) b102 b215 b179 b251 b143 b23 b14 b249 b105

theorem d12083 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 17 ∨ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u6x0 (d12076 v h) b17 b6 b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u4x2 (d11564 v h) (neg2 b57) b73 (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d12068 v h) b6 b73 (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b12 : v 12 := u5x0 (d12056 v h) b6 b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b67 : ¬ v 67 := u17x0 (d12077 v h) b61 (neg2 b57) b17 b110 b27 (neg2 b12) (neg2 b19) (neg2 b59) (neg2 b74) b1 b112 b113 (neg2 b69) b30 b73 (neg2 b94)
  have b5 : ¬ v 5 := u12x0 (d12080 v h) b61 (neg2 b57) b17 b110 b27 (neg2 b19) b102 b30 b73 (neg2 b25) (neg2 b94)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b60 : ¬ v 60 := u13x0 (d12081 v h) (neg2 b35) (neg2 b57) b17 b110 b27 (neg2 b59) (neg2 b74) b112 b113 (neg2 b69) b30 b73
  have b79 : ¬ v 79 := u10x0 (d12082 v h) b60 b61 (neg2 b57) b27 (neg2 b19) b102 b30 b73 (neg2 b94)
  have b64 : v 64 := u5x4 h.g21.c3045 b60 b61 (neg2 b94) b79
  have b80 : v 80 := u5x4 h.g21.c3043 b60 b61 (neg2 b94) b79
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b40 : ¬ v 40 := u4x1 h.g8.c690 (neg2 b35) (neg2 b59) (neg2 b64)
  have b75 : v 75 := u5x3 h.g14.c1699 b27 b73 b30 (neg2 b80)
  have b21 : v 21 := u5x1 h.g12.c1342 b17 (neg2 b74) (neg2 b75) b24
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d12084 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 21 ∨ v 17 ∨ ¬ v 74 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : v 68 := u5x4 h.g12.c1340 b17 b21 (neg2 b74) (neg2 b75)
  exact u4x4 (d8545 v h) b1 (neg2 b68) b114 b115

theorem d12085 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : ¬ v 27 := u5x0 (d12068 v h) b6 b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b61 : v 61 := u6x0 (d12083 v h) b17 b6 b73 (neg2 b25) (neg2 b232)
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b75 : ¬ v 75 := u5x0 (d12084 v h) b21 b17 (neg2 b74) b1
  have b76 : v 76 := u5x4 h.g14.c1698 b27 b73 b30 b75
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b67 : v 67 := u5x3 h.g12.c1338 b17 b21 (neg2 b74) (neg2 b76)
  exact u4x4 (d7748 v h) b1 b116 b114 (neg2 b67)

theorem d12087 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 11 ∨ ¬ v 76 ∨ v 249 ∨ ¬ v 12 ∨ v 102 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b14 : v 14 := u9x6 (d11673 v h) b102 b215 b179 b251 b143 b23 b249 b105
  have b13 : v 13 := u6x1 (d11585 v h) (neg2 b74) b215 b179 b251 b23
  exact u4x4 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12) (neg2 b14)

theorem d12088 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 80 ∨ ¬ v 76 ∨ v 249 ∨ v 236 ∨ ¬ v 17 ∨ v 78 ∨ ¬ v 12 ∨ v 102 ∨ v 30 ∨ v 105 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b11 : v 11 := u6x5 (d7684 v h) (neg2 b79) b211 b247 b175 b30
  have b23 : v 23 := u7x0 (d12087 v h) (neg2 b11) (neg2 b76) b249 (neg2 b12) b102 b105
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b8 : v 8 := u5x0 h.g11.c1225 (neg2 b69) b78 b14 b80
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b7 : ¬ v 7 := u4x0 h.g0.c20 (neg2 b11) (neg2 b8) (neg2 b12)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b165 : ¬ v 165 := u3x0 h.g26.c3535 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  exact u4x4 h.g38.c4853 b132 b168 b204 b240

theorem d12089 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 21 ∨ v 249 ∨ v 236 ∨ ¬ v 17 ∨ v 78 ∨ v 27 ∨ ¬ v 12 ∨ v 102 ∨ v 30 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b76 : v 76 := u5x4 h.g14.c1698 b27 b73 b30 b75
  have b80 : ¬ v 80 := u5x4 h.g14.c1699 b27 b73 b30 b75
  have b79 : ¬ v 79 := u12x0 (d12088 v h) b80 (neg2 b76) b249 b236 (neg2 b17) b78 (neg2 b12) b102 b30 b105 (neg2 b25)
  have b20 : v 20 := u5x0 h.g13.c1509 b21 b22 b79 (neg2 b76)
  have b8 : v 8 := u5x0 h.g11.c1219 (neg2 b69) b78 b79 b80
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d12090 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 242 ∨ v 170 ∨ v 206 ∨ v 134 ∨ v 169 ∨ v 205 ∨ v 241 ∨ v 133 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b171 : ¬ v 171 := u3x0 h.g27.c3576 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b135 : ¬ v 135 := u3x0 h.g24.c3344 (neg2 b76) b21
  have b172 : ¬ v 172 := u4x0 h.g27.c3581 b169 b170 b171
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d12091 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 249 ∨ v 236 ∨ ¬ v 17 ∨ v 78 ∨ v 27 ∨ ¬ v 12 ∨ v 70 ∨ v 30 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inl z))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b75 : v 75 := u12x0 (d12089 v h) b21 b249 b236 (neg2 b17) b78 b27 (neg2 b12) b102 b30 b73 (neg2 b25)
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b177 : ¬ v 177 := u3x0 h.g27.c3609 (neg2 b69) b14
  have b213 : ¬ v 213 := u3x0 h.g30.c3841 (neg2 b69) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b18 : v 18 := u5x0 h.g12.c1415 b21 b70 b23 b72
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d12092 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 210 ∨ v 174 ∨ v 246 ∨ v 61 ∨ v 78 ∨ v 27 ∨ ¬ v 12 ∨ ¬ v 59 ∨ v 112 ∨ ¬ v 101 ∨ v 30 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1701 b27 b73 b30 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b8 : v 8 := u3x2 h.g22.c3162 (neg2 b109) (neg2 b69)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b11 : ¬ v 11 := u4x1 h.g0.c20 (neg2 b7) (neg2 b8) (neg2 b12)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b5 : v 5 := u4x2 (d7895 v h) b76 b11 b13
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b96 : ¬ v 96 := u5x4 h.g21.c3035 b60 b61 b78 b79
  have b80 : v 80 := u5x4 h.g21.c3043 b60 b61 (neg2 b94) b79
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  exact u7x7 (d11504 v h) b11 b210 b174 b246 b175 b211 b247

theorem d12093 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 61 ∨ v 249 ∨ v 236 ∨ ¬ v 17 ∨ v 78 ∨ v 27 ∨ ¬ v 12 ∨ v 102 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b76 : v 76 := u14x0 (d12092 v h) b210 b174 b246 b61 b78 b27 (neg2 b12) (neg2 b59) b112 (neg2 b101) b30 b73 (neg2 b94)
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b31 : ¬ v 31 := u7x0 (d12053 v h) b249 (neg2 b17) (neg2 b76) b102 b105 (neg2 b25)
  have b77 : ¬ v 77 := u10x0 (d11506 v h) b138 b210 b174 b246 b175 b211 b139 b247 b30
  have b80 : ¬ v 80 := u5x4 h.g15.c1705 b27 b73 b30 b31
  have b79 : ¬ v 79 := u12x0 (d12088 v h) b80 (neg2 b76) b249 b236 (neg2 b17) b78 (neg2 b12) b102 b30 b105 (neg2 b25)
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d12094 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b12 : v 12 := u5x0 (d12056 v h) b6 b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u5x0 (d12068 v h) b6 b73 (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b17 : v 17 := u5x0 (d12085 v h) b6 b73 (neg2 b25) (neg2 b232)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b236 : ¬ v 236 := u2x0 h.g31.c3988 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b21 : v 21 := u11x0 (d12091 v h) b249 b236 (neg2 b17) b78 b27 (neg2 b12) b70 b30 b73 (neg2 b25)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b75 : ¬ v 75 := u13x0 (d12093 v h) b61 b249 b236 (neg2 b17) b78 b27 (neg2 b12) b102 b30 b73 (neg2 b25) (neg2 b94)
  have b76 : v 76 := u5x4 h.g14.c1698 b27 b73 b30 b75
  have b32 : v 32 := u5x4 h.g14.c1700 b27 b73 b30 b75
  have b80 : ¬ v 80 := u5x4 h.g14.c1699 b27 b73 b30 b75
  have b79 : ¬ v 79 := u12x0 (d12088 v h) b80 (neg2 b76) b249 b236 (neg2 b17) b78 (neg2 b12) b102 b30 b105 (neg2 b25)
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b8 : v 8 := u5x0 h.g11.c1219 (neg2 b69) b78 b79 b80
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b60 : v 60 := u5x0 h.g21.c3043 b61 (neg2 b94) b79 b80
  have b11 : ¬ v 11 := u4x1 h.g0.c20 (neg2 b7) (neg2 b8) (neg2 b12)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b5 : ¬ v 5 := u4x0 h.g2.c182 (neg2 b7) (neg2 b59) (neg2 b60)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  exact u4x4 (d7891 v h) b75 b11 b5 b15

theorem d12095 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 61 ∨ v 80 ∨ v 78 ∨ ¬ v 69 ∨ ¬ v 59 ∨ ¬ v 6 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : v 60 := u5x0 h.g21.c3043 b61 (neg2 b94) b79 b80
  have b8 : v 8 := u5x0 h.g11.c1219 (neg2 b69) b78 b79 b80
  exact u4x4 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59) (neg2 b60)

theorem d12096 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 251 ∨ ¬ v 76 ∨ ¬ v 19 ∨ v 102 ∨ ¬ v 59 ∨ ¬ v 6 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b23 : ¬ v 23 := u4x1 h.g5.c493 (neg2 b19) (neg2 b59) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  exact u9x9 (d11673 v h) b102 b215 b179 b251 b143 b23 b14 b249 b105

theorem d12097 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b102 : ¬ v 102 := u3x2 (d11765 v h) (neg2 b106) (neg2 b232)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b76 : v 76 := u5x4 h.g14.c1698 b27 b73 b30 b75
  have b32 : v 32 := u5x4 h.g14.c1700 b27 b73 b30 b75
  have b80 : ¬ v 80 := u5x4 h.g14.c1699 b27 b73 b30 b75
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b21 : v 21 := u12x0 (d12070 v h) b57 b17 b27 (neg2 b19) (neg2 b59) (neg2 b74) b1 b113 b30 b73 (neg2 b94)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b236 : ¬ v 236 := u2x0 h.g31.c3988 b93
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b64 : v 64 := u5x4 h.g20.c2802 b57 b61 (neg2 b94) b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2801 b57 b61 (neg2 b94) b67
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b79 : v 79 := u8x0 (d12095 v h) b61 b80 b78 (neg2 b69) (neg2 b59) (neg2 b6) (neg2 b94)
  have b63 : ¬ v 63 := u8x0 (d12096 v h) b251 (neg2 b76) (neg2 b19) b102 (neg2 b59) (neg2 b6) b105
  have b60 : v 60 := u5x0 h.g21.c3049 b61 (neg2 b94) b63 b80
  have b28 : ¬ v 28 := u4x0 h.g7.c610 (neg2 b32) (neg2 b60) (neg2 b64)
  have b8 : ¬ v 8 := u4x1 h.g4.c350 (neg2 b6) (neg2 b59) (neg2 b60)
  have b20 : ¬ v 20 := u4x1 h.g5.c490 (neg2 b19) (neg2 b59) (neg2 b60)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b128 : ¬ v 128 := u3x0 h.g24.c3294 (neg2 b69) b8
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b164 : ¬ v 164 := u3x0 h.g26.c3526 (neg2 b69) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b165 : ¬ v 165 := u3x0 h.g26.c3535 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  exact u4x4 h.g38.c4853 b132 b168 b204 b240

theorem d12098 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 80 ∨ v 27 ∨ v 61 ∨ ¬ v 59 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b102 : ¬ v 102 := u3x2 (d11765 v h) (neg2 b106) (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b79 : v 79 := u8x0 (d12095 v h) b61 b80 b78 (neg2 b69) (neg2 b59) (neg2 b6) (neg2 b94)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b76 : v 76 := u5x4 h.g14.c1701 b27 b73 b30 (neg2 b79)
  exact u5x5 (d11505 v h) b17 (neg2 b75) b113 (neg2 b74) (neg2 b76)

theorem d12099 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 27 ∨ v 61 ∨ ¬ v 59 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b106 : ¬ v 106 := u11x0 (d12098 v h) b80 b27 b61 (neg2 b59) (neg2 b19) (neg2 b75) (neg2 b6) b30 b73 (neg2 b232)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b60 : v 60 := u5x0 h.g21.c3043 b61 (neg2 b94) b79 b80
  have b8 : ¬ v 8 := u4x1 h.g4.c350 (neg2 b6) (neg2 b59) (neg2 b60)
  have b20 : ¬ v 20 := u4x1 h.g5.c490 (neg2 b19) (neg2 b59) (neg2 b60)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b21 : v 21 := u5x1 h.g13.c1493 b20 b78 (neg2 b75) b80
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b19) (neg2 b21)

theorem d12100 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 10 ∨ v 20 ∨ ¬ v 60 ∨ v 191 ∨ v 155 ∨ v 156 ∨ v 192 ∨ v 18 ∨ ¬ v 58 ∨ v 111 ∨ v 110 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b112 : ¬ v 112 := u3x0 h.g22.c3187 (neg2 b76) b20
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b2 : ¬ v 2 := u4x0 h.g2.c177 (neg2 b7) (neg2 b58) (neg2 b60)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  exact u5x5 h.g40.c5181 b10 b122 b158 b194 b61

theorem d12101 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 64 ∨ ¬ v 58 ∨ ¬ v 31 ∨ v 61 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b63 : ¬ v 63 := u4x3 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58)
  exact u5x5 h.g20.c2808 b57 b61 (neg2 b94) b63 b64

theorem d12102 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 60 ∨ ¬ v 102 ∨ v 79 ∨ ¬ v 31 ∨ ¬ v 80 ∨ v 78 ∨ v 61 ∨ ¬ v 59 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b20 : ¬ v 20 := u4x1 h.g5.c490 (neg2 b19) (neg2 b59) (neg2 b60)
  have b8 : ¬ v 8 := u4x1 h.g4.c350 (neg2 b6) (neg2 b59) (neg2 b60)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b16 : v 16 := u5x4 h.g12.c1257 b8 b10 (neg2 b70) b79
  have b24 : ¬ v 24 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b19)
  have b64 : ¬ v 64 := u4x3 h.g4.c354 (neg2 b6) (neg2 b16) (neg2 b59)
  have b77 : v 77 := u5x1 h.g13.c1441 b20 b78 (neg2 b75) b24
  have b76 : ¬ v 76 := u13x0 (d12100 v h) b10 b20 (neg2 b60) b191 b155 b156 b192 b18 (neg2 b58) b111 b110 b61
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b26 : ¬ v 26 := u7x0 (d12101 v h) b64 (neg2 b58) (neg2 b31) b61 (neg2 b25) (neg2 b94)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g38.c4935 b8 b122 b158 b194 b230

theorem d12103 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 102 ∨ v 79 ∨ ¬ v 31 ∨ ¬ v 80 ∨ v 78 ∨ v 61 ∨ ¬ v 59 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b8 : ¬ v 8 := u4x1 h.g4.c350 (neg2 b6) (neg2 b59) (neg2 b60)
  have b20 : ¬ v 20 := u4x1 h.g5.c490 (neg2 b19) (neg2 b59) (neg2 b60)
  have b10 : v 10 := u15x0 (d12102 v h) (neg2 b60) (neg2 b102) b79 (neg2 b31) (neg2 b80) b78 b61 (neg2 b59) (neg2 b19) (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b21 : ¬ v 21 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b19)
  have b76 : ¬ v 76 := u5x4 h.g13.c1491 b20 b21 b78 b79
  have b24 : v 24 := u5x4 h.g13.c1495 b20 b21 b78 (neg2 b75)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b19) (neg2 b24)
  have b64 : ¬ v 64 := u4x3 h.g5.c494 (neg2 b19) (neg2 b24) (neg2 b59)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b77 : v 77 := u5x1 h.g11.c1194 b8 b78 b79 b16
  have b26 : ¬ v 26 := u7x0 (d12101 v h) b64 (neg2 b58) (neg2 b31) b61 (neg2 b25) (neg2 b94)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g38.c4935 b8 b122 b158 b194 b230

theorem d12104 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 26 ∨ v 16 ∨ v 24 ∨ v 18 ∨ v 79 ∨ ¬ v 80 ∨ v 78 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b20 : v 20 := u5x0 h.g13.c1495 b21 b78 (neg2 b75) b24
  have b22 : v 22 := u5x2 h.g13.c1432 b18 b21 (neg2 b75) b24
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b19) (neg2 b22)
  have b69 : ¬ v 69 := u5x1 h.g11.c1221 b8 b78 b79 b16
  have b77 : v 77 := u5x1 h.g11.c1194 b8 b78 b79 b16
  have b71 : v 71 := u5x3 h.g14.c1618 b26 b69 b30 (neg2 b80)
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  exact u10x10 (d11506 v h) (neg2 b77) b138 b210 b174 b246 b175 b211 b139 b247 b30

theorem d12105 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 157 ∨ v 16 ∨ v 24 ∨ v 191 ∨ v 119 ∨ v 155 ∨ v 18 ∨ ¬ v 70 ∨ v 79 ∨ ¬ v 80 ∨ v 78 ∨ v 61 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b21 : v 21 := u12x0 (d12104 v h) b26 b16 b24 b18 b79 (neg2 b80) b78 (neg2 b19) (neg2 b75) (neg2 b6) b30
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b8 : v 8 := u5x0 h.g12.c1257 b10 (neg2 b70) b79 b16
  have b20 : ¬ v 20 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19)
  have b77 : v 77 := u5x1 h.g13.c1441 b20 b78 (neg2 b75) b24
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  exact u5x5 h.g40.c5181 b10 b122 b158 b194 b61

theorem d12106 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 7 ∨ v 253 ∨ ¬ v 68 ∨ v 32 ∨ ¬ v 26 ∨ v 146 ∨ v 254 ∨ v 218 ∨ v 16 ∨ v 24 ∨ v 74 ∨ ¬ v 31 ∨ v 78 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b20 : ¬ v 20 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b77 : v 77 := u5x1 h.g13.c1441 b20 b78 (neg2 b75) b24
  have b13 : v 13 := u5x3 h.g9.c874 b5 b73 b74 (neg2 b68)
  have b217 : ¬ v 217 := u3x0 h.g30.c3868 (neg2 b77) b32
  have b145 : ¬ v 145 := u3x0 h.g25.c3404 (neg2 b77) b32
  have b2 : ¬ v 2 := u4x0 h.g0.c68 (neg2 b13) (neg2 b26) (neg2 b31)
  exact u11x11 (d11821 v h) b2 b253 b16 b217 b254 b218 b146 b24 b145 b105 (neg2 b232)

theorem d12107 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 146 ∨ v 254 ∨ v 182 ∨ v 218 ∨ v 16 ∨ v 24 ∨ ¬ v 64 ∨ v 74 ∨ ¬ v 58 ∨ v 79 ∨ ¬ v 31 ∨ v 78 ∨ v 61 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b32 : ¬ v 32 := u4x1 h.g7.c601 (neg2 b26) (neg2 b58) (neg2 b64)
  have b63 : ¬ v 63 := u4x3 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b68 : v 68 := u5x4 h.g20.c2806 b57 b61 (neg2 b94) b63
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b7 : v 7 := u4x3 (d7899 v h) b79 b78 (neg2 b68)
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b8 : ¬ v 8 := u19x0 (d12106 v h) (neg2 b7) b253 (neg2 b68) b32 (neg2 b26) b146 b254 b218 b16 b24 b74 (neg2 b31) b78 (neg2 b19) (neg2 b75) (neg2 b6) b73 (neg2 b232)
  have b77 : v 77 := u5x1 h.g11.c1194 b8 b78 b79 b16
  have b217 : ¬ v 217 := u3x0 h.g30.c3868 (neg2 b77) b32
  have b181 : ¬ v 181 := u3x0 h.g27.c3636 (neg2 b77) b32
  have b145 : ¬ v 145 := u3x0 h.g25.c3404 (neg2 b77) b32
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d12108 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 27 ∨ v 61 ∨ ¬ v 59 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b80 : v 80 := u10x0 (d12099 v h) b27 b61 (neg2 b59) (neg2 b19) (neg2 b75) (neg2 b6) b30 b73 (neg2 b232)
  have b79 : ¬ v 79 := u5x3 h.g14.c1702 b27 b73 b30 (neg2 b80)
  have b31 : v 31 := u5x3 h.g15.c1705 b27 b73 b30 (neg2 b80)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b60 : ¬ v 60 := u14x0 (d12103 v h) (neg2 b102) b79 (neg2 b31) (neg2 b80) b78 b61 (neg2 b59) (neg2 b19) (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b64 : v 64 := u5x4 h.g21.c3045 b60 b61 (neg2 b94) b79
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b26 : ¬ v 26 := u18x0 (d12107 v h) b146 b254 b182 b218 b16 b24 (neg2 b64) b74 (neg2 b58) b79 (neg2 b31) b78 b61 (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  exact u17x17 (d12105 v h) b26 b157 b16 b24 b191 b119 b155 b18 (neg2 b70) b79 (neg2 b80) b78 b61 (neg2 b19) (neg2 b75) (neg2 b6) b30

theorem d12109 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 61 ∨ ¬ v 59 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u10x0 (d12099 v h) b27 b61 (neg2 b59) (neg2 b19) (neg2 b75) (neg2 b6) b30 b73 (neg2 b232)
  have b79 : ¬ v 79 := u5x3 h.g14.c1702 b27 b73 b30 (neg2 b80)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b102 : ¬ v 102 := u8x0 (d12108 v h) b27 b61 (neg2 b59) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b8 : v 8 := u3x2 h.g22.c3162 (neg2 b109) (neg2 b69)
  have b76 : ¬ v 76 := u5x4 (d11505 v h) b17 (neg2 b75) b113 (neg2 b74)
  have b21 : v 21 := u5x1 (d12084 v h) (neg2 b75) b17 (neg2 b74) b1
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  exact u10x10 (d12031 v h) b5 (neg2 b21) (neg2 b59) (neg2 b74) (neg2 b6) b1 (neg2 b3) b33 b105 (neg2 b232)

theorem d12110 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 27 ∨ v 61 ∨ ¬ v 59 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  have b17 : ¬ v 17 := u4x0 h.g4.c366 (neg2 b19) (neg2 b25) (neg2 b27)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b26 : ¬ v 26 := u4x0 h.g7.c596 (neg2 b27) (neg2 b58) (neg2 b59)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b79 : ¬ v 79 := u5x3 h.g14.c1621 b26 b69 b30 (neg2 b80)
  have b31 : v 31 := u5x3 h.g14.c1624 b26 b69 b30 (neg2 b80)
  have b60 : ¬ v 60 := u14x0 (d12103 v h) (neg2 b102) b79 (neg2 b31) (neg2 b80) b78 b61 (neg2 b59) (neg2 b19) (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b14 : ¬ v 14 := u4x1 h.g2.c241 (neg2 b6) (neg2 b27) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c381 (neg2 b19) (neg2 b27) (neg2 b31)
  have b63 : ¬ v 63 := u4x3 h.g7.c605 (neg2 b27) (neg2 b31) (neg2 b59)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b96 : ¬ v 96 := u5x4 h.g21.c3035 b60 b61 b78 b79
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b144 : ¬ v 144 := u5x1 h.g43.c5876 b14 b47 b194 b63
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d12111 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 80 ∨ v 78 ∨ ¬ v 70 ∨ v 61 ∨ ¬ v 59 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : v 60 := u5x0 h.g21.c3043 b61 (neg2 b94) b79 b80
  have b8 : ¬ v 8 := u4x1 h.g4.c350 (neg2 b6) (neg2 b59) (neg2 b60)
  have b20 : ¬ v 20 := u4x1 h.g5.c490 (neg2 b19) (neg2 b59) (neg2 b60)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b21 : v 21 := u5x1 h.g13.c1493 b20 b78 (neg2 b75) b80
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b19) (neg2 b21)

theorem d12112 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 59 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b27 : v 27 := u7x0 (d12109 v h) b61 (neg2 b59) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b17 : ¬ v 17 := u4x0 h.g4.c366 (neg2 b19) (neg2 b25) (neg2 b27)
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  have b26 : ¬ v 26 := u4x0 h.g7.c596 (neg2 b27) (neg2 b58) (neg2 b59)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b80 : ¬ v 80 := u11x0 (d12110 v h) (neg2 b27) b61 (neg2 b59) (neg2 b19) (neg2 b75) (neg2 b6) b30 b73 (neg2 b25) (neg2 b94)
  have b79 : v 79 := u10x0 (d12111 v h) b80 b78 (neg2 b70) b61 (neg2 b59) (neg2 b19) (neg2 b75) (neg2 b6) (neg2 b94)
  have b32 : v 32 := u5x4 h.g14.c1622 b26 b69 b30 (neg2 b79)
  have b24 : ¬ v 24 := u4x1 h.g4.c382 (neg2 b19) (neg2 b27) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b27) (neg2 b32)
  have b64 : ¬ v 64 := u4x3 h.g7.c606 (neg2 b27) (neg2 b32) (neg2 b59)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b148 : ¬ v 148 := u5x1 h.g44.c6201 b16 b48 b194 b64
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d12113 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 61 ∨ ¬ v 59 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b17 : ¬ v 17 := u4x0 h.g4.c366 (neg2 b19) (neg2 b25) (neg2 b27)
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b29 : ¬ v 29 := u4x1 h.g7.c603 (neg2 b27) (neg2 b59) (neg2 b61)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  have b26 : ¬ v 26 := u4x0 h.g7.c596 (neg2 b27) (neg2 b58) (neg2 b59)
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b31 : v 31 := u5x3 h.g14.c1677 b26 b29 b30 b72
  exact u4x4 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41) (neg2 b47)

theorem d12114 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 69 ∨ v 74 ∨ v 76 ∨ ¬ v 58 ∨ ¬ v 70 ∨ v 27 ∨ v 21 ∨ ¬ v 59 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  have b43 : v 43 := u7x1 (d11318 v h) b74 (neg2 b41) b27 b76 b73 (neg2 b25)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b3 : ¬ v 3 := u4x0 h.g3.c282 (neg2 b6) (neg2 b41) (neg2 b43)
  have b17 : ¬ v 17 := u4x0 h.g5.c422 (neg2 b19) (neg2 b41) (neg2 b43)
  have b42 : ¬ v 42 := u4x0 h.g8.c736 (neg2 b43) (neg2 b58) (neg2 b59)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  have b46 : v 46 := u5x2 h.g17.c2192 b42 b69 b47 b72
  exact u4x4 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43) (neg2 b46)

theorem d12115 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ v 78 ∨ v 21 ∨ v 10 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  have b20 : v 20 := u5x0 h.g13.c1493 b21 b78 (neg2 b75) b80
  exact u4x4 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19) (neg2 b20)

theorem d12116 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 74 ∨ v 76 ∨ ¬ v 58 ∨ ¬ v 70 ∨ v 27 ∨ v 21 ∨ ¬ v 59 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b69 : ¬ v 69 := u3x1 h.g25.c3460 (neg2 b154) b4
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  exact u14x14 (d12114 v h) (neg2 b41) b69 b74 b76 (neg2 b58) (neg2 b70) b27 b21 (neg2 b59) (neg2 b19) (neg2 b75) (neg2 b6) b73 (neg2 b25)

theorem d12117 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 80 ∨ v 33 ∨ v 74 ∨ v 160 ∨ v 196 ∨ v 78 ∨ ¬ v 59 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b114 : v 114 := u13x0 (d12038 v h) (neg2 b80) b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  exact u3x3 h.g23.c3208 (neg2 b114) (neg2 b94) b57

theorem d12118 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 59 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b61 : v 61 := u6x0 (d12112 v h) (neg2 b59) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u10x0 (d12113 v h) (neg2 b61) (neg2 b59) (neg2 b19) (neg2 b75) (neg2 b6) b30 b73 (neg2 b25) (neg2 b94)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b80 : v 80 := u8x0 (d12115 v h) b79 b78 b21 b10 (neg2 b19) (neg2 b75) (neg2 b6)
  have b154 : ¬ v 154 := u13x0 (d12116 v h) b74 b76 (neg2 b58) (neg2 b70) b27 b21 (neg2 b59) (neg2 b19) (neg2 b75) (neg2 b6) b73 (neg2 b25)
  have b261 : ¬ v 261 := u12x0 (d12117 v h) (neg2 b80) b33 b74 b160 b196 b78 (neg2 b59) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b26 : v 26 := u3x2 h.g26.c3486 (neg2 b157) (neg2 b80)
  have b29 : ¬ v 29 := u4x1 h.g7.c598 (neg2 b26) (neg2 b58) (neg2 b61)
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b135 : ¬ v 135 := u3x0 h.g24.c3345 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d12119 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b61 : v 61 := u6x0 (d12112 v h) (neg2 b59) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b102 : ¬ v 102 := u6x0 (d12118 v h) (neg2 b59) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  exact u5x5 (d12084 v h) (neg2 b75) b21 b17 (neg2 b74) b1

theorem d12120 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 61 ∨ ¬ v 74 ∨ v 21 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : ¬ v 59 := u5x0 (d12119 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b116 : v 116 := u7x1 (d12024 v h) (neg2 b74) (neg2 b75) (neg2 b6) (neg2 b3) b113 (neg2 b232)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b1 : v 1 := u5x4 (d12084 v h) (neg2 b75) b21 b17 (neg2 b74)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b39 : v 39 := u6x5 (d11343 v h) (neg2 b84) b250 b214 b178 b13
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b37 : ¬ v 37 := u4x0 h.g8.c696 (neg2 b39) (neg2 b61) (neg2 b63)
  exact u5x5 h.g15.c1817 b33 b37 b66 b67 (neg2 b84)

theorem d12121 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 63 ∨ v 76 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 19 ∨ v 30 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b31 : ¬ v 31 := u4x1 h.g7.c600 (neg2 b26) (neg2 b58) (neg2 b63)
  exact u5x5 h.g15.c1704 b27 b73 b30 b31 b76

theorem d12122 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 79 ∨ v 2 ∨ v 3 ∨ v 78 ∨ v 26 ∨ v 33 ∨ ¬ v 18 ∨ ¬ v 74 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b20 : v 20 := u5x0 h.g13.c1502 b21 (neg2 b74) (neg2 b75) b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b17 : v 17 := u5x0 h.g12.c1340 b21 (neg2 b74) (neg2 b75) b68
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  exact u10x10 (d11828 v h) b5 b2 b60 b8 (neg2 b20) (neg2 b17) b3 (neg2 b18) (neg2 b19) b33

theorem d12123 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 2 ∨ v 69 ∨ v 26 ∨ ¬ v 74 ∨ v 21 ∨ v 228 ∨ ¬ v 107 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b72 : v 72 := u5x4 h.g14.c1617 b26 b69 b30 b71
  have b80 : ¬ v 80 := u5x4 h.g14.c1618 b26 b69 b30 b71
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b20 : v 20 := u5x0 h.g13.c1502 b21 (neg2 b74) (neg2 b75) b80
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b44 : ¬ v 44 := u4x3 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b43)
  exact u5x5 h.g38.c4953 b8 b122 b44 b194 b230

theorem d12124 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 3 ∨ v 26 ∨ v 33 ∨ ¬ v 74 ∨ v 21 ∨ v 228 ∨ ¬ v 58 ∨ ¬ v 107 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u12x0 (d12123 v h) b2 b69 b26 (neg2 b74) b21 b228 (neg2 b107) (neg2 b19) (neg2 b75) (neg2 b6) b30
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b79 : v 79 := u14x1 (d12122 v h) (neg2 b157) b2 b3 b78 b26 b33 (neg2 b18) (neg2 b74) b21 (neg2 b58) (neg2 b19) (neg2 b75) (neg2 b6)
  exact u5x5 h.g14.c1620 b26 b69 b30 (neg2 b79) b72

theorem d12125 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 26 ∨ ¬ v 63 ∨ v 33 ∨ ¬ v 74 ∨ v 21 ∨ v 228 ∨ ¬ v 107 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b2 : v 2 := u13x0 (d12124 v h) b3 b26 b33 (neg2 b74) b21 b228 (neg2 b58) (neg2 b107) (neg2 b19) (neg2 b75) (neg2 b6) b30
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b180 : v 180 := u5x2 (d8456 v h) (neg2 b68) b13 b23 b5
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  exact u4x4 h.g27.c3631 (neg2 b180) b177 b178 b179

theorem d12126 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 21 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b59 : ¬ v 59 := u5x0 (d12119 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b26 : ¬ v 26 := u8x0 (d12121 v h) (neg2 b63) b76 (neg2 b18) (neg2 b58) (neg2 b19) b30 b73
  have b3 : v 3 := u13x0 (d12125 v h) b26 (neg2 b63) b33 (neg2 b74) b21 b228 (neg2 b107) (neg2 b19) (neg2 b75) (neg2 b6) b30 (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b24 : v 24 := u7x2 (d11824 v h) (neg2 b102) b21 (neg2 b3) (neg2 b74) b105 (neg2 b232)
  have b61 : ¬ v 61 := u8x1 (d12120 v h) (neg2 b3) (neg2 b74) b21 (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b1 : v 1 := u5x4 (d12084 v h) (neg2 b75) b21 b17 (neg2 b74)
  have b64 : ¬ v 64 := u4x3 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b63)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b67 : v 67 := u5x3 h.g20.c2802 b57 b61 (neg2 b94) b64
  exact u3x3 h.g22.c3144 (neg2 b107) (neg2 b67) b5

theorem d12127 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 76 ∨ v 74 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b114 : v 114 := u9x1 (d11932 v h) b17 b74 (neg2 b75) (neg2 b6) (neg2 b3) b33 b73 (neg2 b25)
  exact u3x3 h.g23.c3208 (neg2 b114) (neg2 b94) b57

theorem d12128 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 18 ∨ v 76 ∨ v 21 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u6x0 (d12126 v h) b21 (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u9x0 (d12127 v h) b76 b74 (neg2 b19) (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b59 : ¬ v 59 := u5x0 (d12119 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b26 : ¬ v 26 := u8x0 (d12121 v h) (neg2 b63) b76 (neg2 b18) (neg2 b58) (neg2 b19) b30 b73
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b57 : ¬ v 57 := u4x2 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b63)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b43 : v 43 := u5x0 h.g18.c2255 b73 b74 b47 b76
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  have b46 : v 46 := u5x2 h.g17.c2192 b42 b69 b47 b72
  have b22 : ¬ v 22 := u4x1 h.g5.c436 (neg2 b19) (neg2 b43) (neg2 b46)
  have b24 : v 24 := u5x4 h.g12.c1354 b17 b21 b22 b23
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b19) (neg2 b24)
  have b5 : ¬ v 5 := u7x2 (d12004 v h) (neg2 b24) (neg2 b19) (neg2 b6) (neg2 b70) (neg2 b262) (neg2 b71)
  have b48 : ¬ v 48 := u4x3 h.g5.c438 (neg2 b19) (neg2 b24) (neg2 b43)
  have b40 : ¬ v 40 := u7x5 (d11847 v h) b5 b17 b21 (neg2 b19) (neg2 b75) (neg2 b232)
  exact u5x5 h.g44.c6226 b16 b40 b48 b194 b230

theorem d12129 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 17 ∨ v 76 ∨ v 74 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  exact u7x7 (d11318 v h) b74 b43 (neg2 b41) b27 b76 b73 (neg2 b25)

theorem d12130 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 76 ∨ v 21 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u6x0 (d12126 v h) b21 (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u9x0 (d12127 v h) b76 b74 (neg2 b19) (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b59 : ¬ v 59 := u5x0 (d12119 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b17 : v 17 := u8x0 (d12128 v h) (neg2 b18) b76 b21 (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b41 : ¬ v 41 := u7x0 (d12129 v h) (neg2 b17) b76 b74 (neg2 b19) b73 (neg2 b25)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b51 : ¬ v 51 := u4x3 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b49)
  exact u7x7 (d11323 v h) b74 b51 (neg2 b49) b27 b76 b73 (neg2 b25)

theorem d12131 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 3 ∨ v 76 ∨ v 74 ∨ v 59 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b41 : ¬ v 41 := u7x0 (d12129 v h) (neg2 b17) b76 b74 (neg2 b19) b73 (neg2 b25)
  have b57 : ¬ v 57 := u7x2 (d11310 v h) b74 b59 b27 b76 b73 (neg2 b25)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b51 : ¬ v 51 := u4x3 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b49)
  exact u7x7 (d11323 v h) b74 b51 (neg2 b49) b27 b76 b73 (neg2 b25)

theorem d12132 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 21 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : ¬ v 74 := u6x0 (d12126 v h) b21 (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b59 : ¬ v 59 := u5x0 (d12119 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b3 : ¬ v 3 := u9x0 (d12127 v h) b76 b74 (neg2 b19) (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : ¬ v 18 := u7x0 (d12130 v h) b76 b21 (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : ¬ v 17 := u8x0 (d12131 v h) b3 b76 b74 b59 (neg2 b19) b73 (neg2 b25)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b19) (neg2 b22)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b326 : v 326 := u4x1 h.g50.c6992 (neg2 b94) b327 b328
  have b57 : v 57 := u2x1 (d8073 v h) (neg2 b326)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b31 : ¬ v 31 := u4x1 h.g7.c594 (neg2 b25) (neg2 b57) (neg2 b63)
  exact u5x5 h.g14.c1623 b26 b69 b30 b31 b72

theorem d12133 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 114 ∨ ¬ v 76 ∨ v 21 ∨ ¬ v 102 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : v 113 := u5x3 (d11743 v h) b17 (neg2 b75) b114 (neg2 b76)
  have b66 : v 66 := u5x2 h.g12.c1332 b17 b21 (neg2 b75) (neg2 b76)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  exact u2x2 (d9839 v h) (neg2 b2) (neg2 b1)

theorem d12135 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 168 ∨ ¬ v 20 ∨ v 27 ∨ ¬ v 17 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b132 : v 132 := u5x1 h.g37.c4777 b27 b168 (neg2 b199) b59
  exact u2x2 (d8049 v h) (neg2 b132) b7

theorem d12136 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 20 ∨ v 27 ∨ ¬ v 17 ∨ v 3 ∨ ¬ v 107 ∨ v 59 ∨ ¬ v 19 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b1 : ¬ v 1 := u6x0 (d12135 v h) b168 (neg2 b20) b27 (neg2 b17) b59
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b196 : ¬ v 196 := u3x0 h.g28.c3738 (neg2 b94) b59
  have b35 : v 35 := u5x1 h.g38.c4831 b27 b168 (neg2 b199) b59
  have b132 : v 132 := u5x1 h.g37.c4777 b27 b168 (neg2 b199) b59
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b198 : ¬ v 198 := u6x0 (d11881 v h) b5 b3 (neg2 b107) b33 (neg2 b232)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  exact u4x4 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b49) (neg2 b51)

theorem d12137 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 267 ∨ ¬ v 20 ∨ v 79 ∨ v 78 ∨ ¬ v 17 ∨ v 3 ∨ ¬ v 107 ∨ ¬ v 19 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b2 : ¬ v 2 := u11x0 (d11827 v h) b79 b78 (neg2 b20) b3 (neg2 b107) (neg2 b6) (neg2 b18) (neg2 b19) b33 (neg2 b232)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  exact u10x10 (d11828 v h) b5 b2 b60 b8 (neg2 b20) (neg2 b17) b3 (neg2 b18) (neg2 b19) b33

theorem d12138 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 21 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b76 : v 76 := u6x0 (d12132 v h) b21 (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : ¬ v 59 := u5x0 (d12119 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b17 : v 17 := u6x0 (d12133 v h) b114 (neg2 b76) b21 (neg2 b102) (neg2 b75)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b20 : v 20 := u5x0 h.g13.c1494 b21 b78 (neg2 b75) (neg2 b76)
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b199 : ¬ v 199 := u10x0 (d12136 v h) (neg2 b20) b27 (neg2 b17) b3 (neg2 b107) b59 (neg2 b19) (neg2 b6) (neg2 b232)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b5 : v 5 := u11x0 (d12137 v h) b267 (neg2 b20) b79 b78 (neg2 b17) b3 (neg2 b107) (neg2 b19) (neg2 b6) (neg2 b232)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b51 : v 51 := u5x3 h.g37.c4780 b27 b132 b168 b59
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b56 : ¬ v 56 := u4x3 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b51)
  have b52 : ¬ v 52 := u4x3 h.g5.c462 (neg2 b19) (neg2 b20) (neg2 b51)
  have b10 : v 10 := u5x1 h.g12.c1248 b8 b78 b79 b16
  have b53 : v 53 := u5x1 h.g20.c2711 b52 b78 b79 b56
  exact u4x4 h.g3.c323 (neg2 b6) (neg2 b10) (neg2 b51) (neg2 b53)

theorem d12139 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : ¬ v 59 := u5x0 (d12119 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b76 : v 76 := u6x0 (d12132 v h) b21 (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b3 : v 3 := u6x0 (d12138 v h) b21 (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b66 : v 66 := u5x2 h.g12.c1332 b17 b21 (neg2 b75) (neg2 b76)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b1 : v 1 := u4x0 (d8280 v h) b116 b115 (neg2 b66)
  exact u2x2 (d9839 v h) (neg2 b2) (neg2 b1)

theorem d12140 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ v 17 ∨ ¬ v 76 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u5x0 (d12139 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : ¬ v 59 := u5x0 (d12119 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b114 : v 114 := u5x2 (d11743 v h) b17 (neg2 b75) b113 (neg2 b76)
  have b74 : ¬ v 74 := u5x3 (d11505 v h) b17 (neg2 b75) b113 (neg2 b76)
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b57 : v 57 := u3x2 h.g23.c3208 (neg2 b114) (neg2 b94)
  have b35 : v 35 := u3x2 h.g31.c3968 (neg2 b232) (neg2 b82)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b33 : ¬ v 33 := u4x2 (d11564 v h) (neg2 b57) b73 (neg2 b25)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b40 : ¬ v 40 := u10x6 (d11853 v h) b5 (neg2 b2) (neg2 b3) (neg2 b21) (neg2 b19) b74 b33 b73 (neg2 b232)
  exact u7x7 (d11960 v h) b5 (neg2 b21) (neg2 b19) (neg2 b107) b40 b33 (neg2 b232)

theorem d12141 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ ¬ v 158 ∨ v 154 ∨ ¬ v 3 ∨ ¬ v 76 ∨ ¬ v 102 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b57 : v 57 := u3x2 h.g23.c3208 (neg2 b114) (neg2 b94)
  have b35 : v 35 := u3x2 h.g31.c3968 (neg2 b232) (neg2 b82)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b18 : ¬ v 18 := u4x0 h.g4.c400 (neg2 b19) (neg2 b34) (neg2 b35)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d12142 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 17 ∨ ¬ v 76 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : ¬ v 59 := u5x0 (d12119 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b2 : ¬ v 2 := u8x0 (d12140 v h) (neg2 b3) b17 (neg2 b76) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b114 : ¬ v 114 := u9x0 (d12141 v h) (neg2 b158) b154 (neg2 b3) (neg2 b76) (neg2 b102) (neg2 b19) (neg2 b75) (neg2 b232)
  have b113 : v 113 := u5x3 (d11743 v h) b17 (neg2 b75) b114 (neg2 b76)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  exact u3x3 (d8738 v h) b35 b5 (neg2 b19)

theorem d12143 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 76 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b21 : v 21 := u5x0 (d12139 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b59 : ¬ v 59 := u5x0 (d12119 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b3 : ¬ v 3 := u7x0 (d12142 v h) b17 (neg2 b76) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b113 : v 113 := u5x3 (d11743 v h) b17 (neg2 b75) b114 (neg2 b76)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b40 : v 40 := u5x1 (d11655 v h) (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b5 : v 5 := u8x0 (d11831 v h) b3 b10 (neg2 b107) (neg2 b6) (neg2 b70) (neg2 b19) (neg2 b40)
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : ¬ v 189 := u4x0 (d7998 v h) b17 b57 b163
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b43 : v 43 := u5x2 h.g38.c4849 b27 b35 (neg2 b199) b59
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b53 : ¬ v 53 := u4x3 h.g7.c648 (neg2 b33) (neg2 b37) (neg2 b49)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  exact u5x5 h.g40.c5205 b10 b122 b45 b53 b61

theorem d12145 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 102 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b43 : v 43 := u3x2 h.g31.c3969 (neg2 b232) (neg2 b86)
  have b42 : v 42 := u3x2 h.g22.c3107 (neg2 b102) (neg2 b86)
  exact u4x4 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42) (neg2 b43)

theorem d12146 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 154 ∨ ¬ v 158 ∨ ¬ v 76 ∨ v 155 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d12147 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 3 ∨ ¬ v 17 ∨ ¬ v 76 ∨ v 155 ∨ v 10 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 102 ∨ ¬ v 19 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b18 : v 18 := u6x0 (d12146 v h) b154 (neg2 b158) (neg2 b76) b155 (neg2 b75)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6696 (neg2 b194) b42
  have b377 : ¬ v 377 := u3x0 h.g55.c7392 (neg2 b194) b42
  have b349 : ¬ v 349 := u3x0 h.g52.c7160 (neg2 b194) b42
  have b53 : ¬ v 53 := u4x3 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b49)
  have b230 : ¬ v 230 := u9x4 (d10215 v h) b42 b349 b377 b293 b348 b376 b292 (neg2 b102)
  have b37 : v 37 := u5x1 h.g40.c5257 b10 b45 b53 b230
  have b122 : v 122 := u5x1 h.g40.c5205 b10 b45 b53 b61
  have b35 : ¬ v 35 := u4x2 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b37)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d12148 (v : Nat → Prop) (h : Inputs v) : v 154 ∨ v 156 ∨ v 79 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 76 ∨ v 155 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 70 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : ¬ v 154 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b18 : v 18 := u6x0 (d12146 v h) b154 (neg2 b158) (neg2 b76) b155 (neg2 b75)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b60 : v 60 := u5x0 h.g21.c3043 b61 (neg2 b94) b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b68 : v 68 := u5x4 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71)
  have b2 : ¬ v 2 := u4x0 h.g2.c177 (neg2 b7) (neg2 b58) (neg2 b60)
  exact u3x3 h.g25.c3483 (neg2 b157) (neg2 b68) b2

theorem d12149 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 107 ∨ ¬ v 19 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b40 : ¬ v 40 := u8x7 (d11831 v h) b5 b3 b10 (neg2 b107) (neg2 b6) (neg2 b70) (neg2 b19)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  exact u5x5 h.g15.c1818 b33 b37 b66 b67 b40

theorem d12150 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : ¬ v 59 := u5x0 (d12119 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b21 : v 21 := u5x0 (d12139 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b17 : v 17 := u6x0 (d12143 v h) (neg2 b76) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b43 : ¬ v 43 := u11x0 (d12147 v h) b3 (neg2 b17) (neg2 b76) b155 b10 (neg2 b21) (neg2 b58) (neg2 b102) (neg2 b19) (neg2 b75)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b154 : v 154 := u16x0 (d12148 v h) b156 b79 b78 (neg2 b17) (neg2 b76) b155 (neg2 b21) (neg2 b58) (neg2 b70) (neg2 b19) (neg2 b75) (neg2 b6) b30 (neg2 b25) (neg2 b94)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b5 : v 5 := u7x0 (d12149 v h) (neg2 b17) (neg2 b21) (neg2 b107) (neg2 b19) (neg2 b6) (neg2 b232)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b19) (neg2 b22)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b199 : ¬ v 199 := u3x1 h.g50.c6987 (neg2 b328) b59
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b194 : v 194 := u5x3 h.g40.c5198 b10 b122 b45 (neg2 b244)
  exact u3x3 h.g48.c6812 (neg2 b307) (neg2 b194) b4

theorem d12151 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 76 ∨ v 59 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b3 : ¬ v 3 := u9x0 (d12127 v h) b76 b74 (neg2 b19) (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b17 : ¬ v 17 := u8x0 (d12131 v h) b3 b76 b74 b59 (neg2 b19) b73 (neg2 b25)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b19) (neg2 b22)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b326 : v 326 := u4x1 h.g50.c6992 (neg2 b94) b327 b328
  have b57 : v 57 := u2x1 (d8073 v h) (neg2 b326)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b31 : ¬ v 31 := u4x1 h.g7.c594 (neg2 b25) (neg2 b57) (neg2 b63)
  exact u5x5 h.g14.c1623 b26 b69 b30 b31 b72

theorem d12152 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 115 ∨ v 26 ∨ v 4 ∨ v 113 ∨ v 155 ∨ v 10 ∨ ¬ v 70 ∨ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b68 : v 68 := u5x4 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71)
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d12153 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b59 : ¬ v 59 := u5x0 (d12119 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b76 : ¬ v 76 := u5x0 (d12150 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b18 : v 18 := u10x0 (d12151 v h) b76 b59 (neg2 b19) (neg2 b75) (neg2 b6) b30 b73 (neg2 b25) (neg2 b94)
  have b26 : ¬ v 26 := u8x0 (d12121 v h) (neg2 b63) b76 (neg2 b18) (neg2 b58) (neg2 b19) b30 b73
  have b21 : v 21 := u5x0 (d12139 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b3 : v 3 := u9x0 (d12152 v h) b115 b26 b4 b113 b155 b10 (neg2 b70) b30
  have b74 : v 74 := u9x2 (d12127 v h) (neg2 b3) b76 (neg2 b19) (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b2 : ¬ v 2 := u9x4 (d12029 v h) (neg2 b102) (neg2 b21) (neg2 b74) (neg2 b6) (neg2 b3) b33 b105 (neg2 b232)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b116 : v 116 := u7x1 (d12024 v h) (neg2 b74) (neg2 b75) (neg2 b6) (neg2 b3) b113 (neg2 b232)
  have b84 : ¬ v 84 := u15x1 (d11834 v h) b2 b186 b150 b222 (neg2 b3) b61 (neg2 b21) b223 (neg2 b107) (neg2 b6) (neg2 b18) (neg2 b102) (neg2 b19) b33
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d12154 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : ¬ v 59 := u5x0 (d12119 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b21 : v 21 := u5x0 (d12139 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b76 : ¬ v 76 := u5x0 (d12150 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b18 : v 18 := u10x0 (d12151 v h) b76 b59 (neg2 b19) (neg2 b75) (neg2 b6) b30 b73 (neg2 b25) (neg2 b94)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b26 : ¬ v 26 := u8x0 (d12121 v h) (neg2 b63) b76 (neg2 b18) (neg2 b58) (neg2 b19) b30 b73
  have b17 : v 17 := u5x0 (d12153 v h) (neg2 b19) b73 (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b5 : v 5 := u7x0 (d12149 v h) (neg2 b17) (neg2 b21) (neg2 b107) (neg2 b19) (neg2 b6) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : v 115 := u9x1 (d12152 v h) b3 b26 b4 b113 b155 b10 (neg2 b70) b30
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b72 : ¬ v 72 := u5x0 (d11874 v h) b10 b1 b3 (neg2 b70)
  exact u5x5 h.g14.c1617 b26 b69 b30 b71 b72

theorem d12155 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 80 ∨ ¬ v 72 ∨ ¬ v 5 ∨ v 3 ∨ v 78 ∨ ¬ v 107 ∨ ¬ v 6 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b67 : v 67 := u5x3 h.g10.c1094 b3 b10 (neg2 b70) (neg2 b72)
  have b1 : v 1 := u5x2 (d11874 v h) (neg2 b72) b10 b3 (neg2 b70)
  have b7 : v 7 := u4x2 (d7901 v h) b80 b78 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  exact u5x5 h.g11.c1246 b8 b10 b78 b79 b80

theorem d12156 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 5 ∨ v 3 ∨ v 26 ∨ v 33 ∨ ¬ v 107 ∨ ¬ v 6 ∨ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b72 : v 72 := u5x4 h.g14.c1617 b26 b69 b30 b71
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  have b80 : ¬ v 80 := u5x4 h.g14.c1618 b26 b69 b30 b71
  have b10 : v 10 := u9x0 (d12155 v h) b80 (neg2 b72) (neg2 b5) b3 b78 (neg2 b107) (neg2 b6) (neg2 b25)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b1 : v 1 := u8x1 (d11865 v h) (neg2 b72) b9 (neg2 b10) b3 (neg2 b6) (neg2 b107) b33
  have b36 : v 36 := u5x0 h.g17.c2062 b37 b78 (neg2 b83) b80
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  exact u5x5 h.g10.c1004 b7 b9 b78 b79 b15

theorem d12157 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 71 ∨ ¬ v 31 ∨ v 72 ∨ ¬ v 5 ∨ v 3 ∨ v 326 ∨ ¬ v 58 ∨ ¬ v 6 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b59 : v 59 := u3x2 h.g50.c6987 (neg2 b328) (neg2 b199)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b41 : v 41 := u6x1 (d11220 v h) (neg2 b71) b4 b122 b3 b12
  exact u7x7 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)

theorem d12158 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 307 ∨ ¬ v 335 ∨ v 247 ∨ ¬ v 31 ∨ v 72 ∨ v 3 ∨ v 57 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 75 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b194 : ¬ v 194 := u3x1 h.g51.c7044 (neg2 b335) b4
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b246 : v 246 := u4x2 h.g32.c4070 (neg2 b248) b245 b247
  have b46 : v 46 := u5x2 h.g17.c2192 b42 b69 b47 b72
  have b22 : v 22 := u3x2 h.g32.c4057 (neg2 b246) (neg2 b75)
  exact u4x4 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41) (neg2 b46)

theorem d12159 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 189 ∨ v 185 ∨ v 225 ∨ v 251 ∨ v 247 ∨ ¬ v 71 ∨ ¬ v 31 ∨ v 188 ∨ v 72 ∨ ¬ v 5 ∨ v 3 ∨ v 57 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 76 ∨ v 74 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : v 37 := u9x0 (d11860 v h) b225 b188 b9 (neg2 b10) b185 b3 (neg2 b6) (neg2 b107)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g3.c276 (neg2 b10) (neg2 b37) (neg2 b39)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b216 : v 216 := u2x1 h.g51.c7042 (neg2 b335)
  have b307 : ¬ v 307 := u3x0 h.g48.c6816 (neg2 b216) b14
  have b4 : v 4 := u12x0 (d12158 v h) b307 (neg2 b335) b247 (neg2 b31) b72 b3 b57 (neg2 b17) (neg2 b18) (neg2 b75) (neg2 b25)
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  exact u5x5 h.g34.c4429 b2 b34 (neg2 b158) b189 b225

theorem d12160 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b186 : ¬ v 186 := u3x0 h.g28.c3672 (neg2 b94) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b115 : ¬ v 115 := u9x0 (d12156 v h) (neg2 b5) b3 b26 b33 (neg2 b107) (neg2 b6) b30 (neg2 b25)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b1 : ¬ v 1 := u11x0 (d12157 v h) (neg2 b71) (neg2 b31) b72 (neg2 b5) b3 b326 (neg2 b58) (neg2 b6) (neg2 b25) (neg2 b94)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b10 : ¬ v 10 := u21x0 (d12159 v h) b189 b185 b225 b251 b247 (neg2 b71) (neg2 b31) b188 b72 (neg2 b5) b3 b57 (neg2 b17) (neg2 b18) b76 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25)
  exact u5x5 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71) b68

theorem d12161 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 273 ∨ v 335 ∨ v 336 ∨ v 194 ∨ v 230 ∨ v 207 ∨ v 243 ∨ ¬ v 71 ∨ v 4 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b122 : v 122 := u5x1 h.g40.c5188 b10 (neg2 b172) b194 b230
  have b334 : ¬ v 334 := u3x0 h.g51.c7039 (neg2 b172) b10
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  exact u5x5 h.g51.c7058 (neg2 b71) b333 b334 b335 b336

theorem d12163 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 21 ∨ ¬ v 3 ∨ v 78 ∨ v 114 ∨ ¬ v 18 ∨ v 33 ∨ v 160 ∨ v 196 ∨ v 74 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b7 : v 7 := u12x0 (d12039 v h) b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b80 : ¬ v 80 := u13x1 (d12038 v h) b114 b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  exact u5x5 h.g13.c1493 b20 b21 b78 (neg2 b75) b80

theorem d12164 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 71 ∨ ¬ v 31 ∨ v 49 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 33 ∨ v 155 ∨ v 160 ∨ v 196 ∨ v 197 ∨ v 74 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b195 : ¬ v 195 := u9x0 (d11897 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b207 : ¬ v 207 := u2x0 h.g29.c3805 b92
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b335 : ¬ v 335 := u2x0 h.g51.c7042 b216
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b10 : v 10 := u11x0 (d12161 v h) b273 b335 b336 b194 b230 b207 b243 (neg2 b71) b4 (neg2 b70)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b2 : ¬ v 2 := u15x0 (d12163 v h) b21 (neg2 b3) b78 b114 (neg2 b18) b33 b160 b196 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b158 : v 158 := u4x1 h.g34.c4365 b122 b194 b230
  have b41 : ¬ v 41 := u4x2 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b47)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d12165 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 83 ∨ v 156 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 33 ∨ v 155 ∨ v 160 ∨ v 196 ∨ v 74 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b2 : ¬ v 2 := u15x0 (d12163 v h) b21 (neg2 b3) b78 b114 (neg2 b18) b33 b160 b196 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d12166 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 158 ∨ v 10 ∨ v 156 ∨ v 14 ∨ v 79 ∨ ¬ v 3 ∨ v 26 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 155 ∨ ¬ v 107 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b8 : v 8 := u5x0 h.g12.c1261 b10 (neg2 b70) b14 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b21 : v 21 := u5x1 h.g13.c1493 b20 b78 (neg2 b75) b80
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  exact u5x5 h.g20.c2800 b57 b61 (neg2 b94) b67 b68

theorem d12167 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ v 78 ∨ v 114 ∨ ¬ v 18 ∨ v 33 ∨ v 160 ∨ v 196 ∨ v 74 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b7 : v 7 := u12x0 (d12039 v h) b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b80 : ¬ v 80 := u13x1 (d12038 v h) b114 b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  have b21 : v 21 := u15x1 (d12163 v h) (neg2 b2) (neg2 b3) b78 b114 (neg2 b18) b33 b160 b196 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b61 : v 61 := u5x1 h.g21.c3043 b60 (neg2 b94) b79 b80
  exact u4x4 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58) (neg2 b61)

theorem d12168 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 69 ∨ v 213 ∨ v 14 ∨ v 4 ∨ ¬ v 3 ∨ v 249 ∨ v 26 ∨ v 141 ∨ ¬ v 107 ∨ ¬ v 6 ∨ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b141 : ¬ v 141 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b72 : v 72 := u5x4 h.g14.c1617 b26 b69 b30 b71
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b177 : v 177 := u10x3 (d11682 v h) (neg2 b72) b213 b141 b250 b142 b214 b178 b14 b249
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  exact u2x2 h.g27.c3607 (neg2 b177) b85

theorem d12169 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 31 ∨ v 49 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 33 ∨ v 155 ∨ v 160 ∨ v 196 ∨ v 197 ∨ v 74 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b2 : ¬ v 2 := u14x0 (d12167 v h) (neg2 b3) b78 b114 (neg2 b18) b33 b160 b196 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b156 : ¬ v 156 := u12x0 (d12168 v h) b69 b213 b14 b4 (neg2 b3) b249 b26 b141 (neg2 b107) (neg2 b6) b30
  have b10 : v 10 := u15x2 (d12166 v h) b2 (neg2 b158) b156 b14 b79 (neg2 b3) b26 (neg2 b17) (neg2 b18) b155 (neg2 b107) (neg2 b75) (neg2 b6) (neg2 b94)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b83 : ¬ v 83 := u16x1 (d12165 v h) (neg2 b10) b156 (neg2 b3) (neg2 b17) (neg2 b18) b33 b155 b160 b196 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  exact u18x18 (d12164 v h) (neg2 b116) (neg2 b71) (neg2 b31) b49 (neg2 b3) (neg2 b17) (neg2 b18) b33 b155 b160 b196 b197 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)

theorem d12170 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 31 ∨ v 49 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 33 ∨ v 155 ∨ v 160 ∨ v 196 ∨ v 197 ∨ v 74 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b69 : v 69 := u18x0 (d12169 v h) (neg2 b31) b49 (neg2 b3) (neg2 b17) (neg2 b18) b33 b155 b160 b196 b197 b74 (neg2 b75) (neg2 b6) b30 b73 (neg2 b25) (neg2 b94)
  have b72 : ¬ v 72 := u8x0 (d11678 v h) (neg2 b69) b250 b142 b214 b178 b14 b249
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b71 : v 71 := u5x3 h.g14.c1671 b26 b29 b30 b72
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b116 : ¬ v 116 := u18x0 (d12164 v h) (neg2 b71) (neg2 b31) b49 (neg2 b3) (neg2 b17) (neg2 b18) b33 b155 b160 b196 b197 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b83 : ¬ v 83 := u16x1 (d12165 v h) (neg2 b10) b156 (neg2 b3) (neg2 b17) (neg2 b18) b33 b155 b160 b196 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d12171 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b3 : v 3 := u7x0 (d12160 v h) (neg2 b17) (neg2 b18) b76 b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b159 : ¬ v 159 := u9x0 (d11896 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b195 : ¬ v 195 := u9x0 (d11897 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b2 : ¬ v 2 := u14x0 (d12167 v h) (neg2 b3) b78 b114 (neg2 b18) b33 b160 b196 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b95 : ¬ v 95 := u7x0 (d9854 v h) b355 b57 b113 b214 b114 b49
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b69 : v 69 := u18x0 (d12169 v h) (neg2 b31) b49 (neg2 b3) (neg2 b17) (neg2 b18) b33 b155 b160 b196 b197 b74 (neg2 b75) (neg2 b6) b30 b73 (neg2 b25) (neg2 b94)
  have b72 : ¬ v 72 := u8x0 (d11678 v h) (neg2 b69) b250 b142 b214 b178 b14 b249
  have b10 : ¬ v 10 := u18x0 (d12170 v h) (neg2 b31) b49 (neg2 b3) (neg2 b17) (neg2 b18) b33 b155 b160 b196 b197 b74 (neg2 b75) (neg2 b6) b30 b73 (neg2 b25) (neg2 b94)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b156 : v 156 := u15x3 (d12166 v h) b2 (neg2 b158) b10 b14 b79 (neg2 b3) b26 (neg2 b17) (neg2 b18) b155 (neg2 b107) (neg2 b75) (neg2 b6) (neg2 b94)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b29 : v 29 := u5x1 h.g14.c1671 b26 b30 b71 b72
  have b77 : ¬ v 77 := u5x1 h.g14.c1644 b26 b30 b71 b72
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b80 : v 80 := u4x3 h.g13.c1517 b77 b78 b79
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b207 : ¬ v 207 := u2x0 h.g29.c3805 b92
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b136 : ¬ v 136 := u3x1 h.g45.c6467 (neg2 b265) b21
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d12172 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 17 ∨ v 76 ∨ v 74 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b114 : v 114 := u9x1 (d11932 v h) b17 b74 (neg2 b75) (neg2 b6) (neg2 b3) b33 b73 (neg2 b25)
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  exact u3x3 h.g23.c3208 (neg2 b114) (neg2 b94) b57

theorem d12173 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 10 ∨ v 326 ∨ ¬ v 116 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 58 ∨ ¬ v 70 ∨ ¬ v 6 ∨ v 30 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b1 : ¬ v 1 := u11x0 (d12157 v h) (neg2 b71) (neg2 b31) b72 (neg2 b5) b3 b326 (neg2 b58) (neg2 b6) (neg2 b25) (neg2 b94)
  have b68 : v 68 := u5x4 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71)
  exact u3x3 h.g23.c3218 (neg2 b116) (neg2 b68) b1

theorem d12174 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 156 ∨ v 10 ∨ v 326 ∨ ¬ v 5 ∨ v 3 ∨ v 115 ∨ v 76 ∨ ¬ v 58 ∨ ¬ v 70 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b26 : v 26 := u12x0 (d12173 v h) b10 b326 (neg2 b116) (neg2 b5) b3 (neg2 b58) (neg2 b70) (neg2 b6) b30 (neg2 b25) (neg2 b94)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b4 : v 4 := u3x2 h.g25.c3476 (neg2 b156) (neg2 b71)
  have b68 : v 68 := u5x4 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71)
  have b27 : ¬ v 27 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b26)
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  exact u11x11 (d12157 v h) (neg2 b1) (neg2 b71) (neg2 b31) b72 (neg2 b5) b3 b326 (neg2 b58) (neg2 b6) (neg2 b25) (neg2 b94)

theorem d12175 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 71 ∨ ¬ v 43 ∨ v 72 ∨ ¬ v 5 ∨ v 69 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b42 : ¬ v 42 := u4x0 h.g8.c736 (neg2 b43) (neg2 b58) (neg2 b59)
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  exact u4x4 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43) (neg2 b46)

theorem d12176 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 10 ∨ v 57 ∨ ¬ v 5 ∨ v 3 ∨ v 115 ∨ v 76 ∨ ¬ v 107 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b26 : v 26 := u12x0 (d12173 v h) b10 b326 (neg2 b116) (neg2 b5) b3 (neg2 b58) (neg2 b70) (neg2 b6) b30 (neg2 b25) (neg2 b94)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b71 : ¬ v 71 := u15x0 (d12174 v h) (neg2 b156) b10 b326 (neg2 b5) b3 b115 b76 (neg2 b58) (neg2 b70) (neg2 b6) b30 b73 (neg2 b25) (neg2 b94)
  have b59 : ¬ v 59 := u7x0 (d12175 v h) b71 (neg2 b43) b72 (neg2 b5) b69 (neg2 b58)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b31 : ¬ v 31 := u4x1 h.g7.c600 (neg2 b26) (neg2 b58) (neg2 b63)
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b27 : v 27 := u5x0 h.g15.c1704 b73 b30 b31 b76
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  exact u4x4 (d7986 v h) b3 b41 b57 b194

theorem d12177 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 156 ∨ v 57 ∨ ¬ v 84 ∨ ¬ v 158 ∨ v 17 ∨ ¬ v 18 ∨ v 33 ∨ v 76 ∨ v 155 ∨ ¬ v 102 ∨ v 74 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b21 : v 21 := u6x1 (d7558 v h) b17 b76 b68 b74 b66
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b63 : v 63 := u5x3 h.g20.c2806 b57 b61 (neg2 b94) b68
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  exact u4x4 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58) (neg2 b63)

theorem d12178 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 57 ∨ ¬ v 5 ∨ v 3 ∨ v 115 ∨ v 17 ∨ ¬ v 18 ∨ v 76 ∨ v 155 ∨ v 74 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b26 : v 26 := u12x0 (d12173 v h) b10 b326 (neg2 b116) (neg2 b5) b3 (neg2 b58) (neg2 b70) (neg2 b6) b30 (neg2 b25) (neg2 b94)
  have b156 : ¬ v 156 := u13x0 (d12176 v h) b10 b57 (neg2 b5) b3 b115 b76 (neg2 b107) (neg2 b6) b30 b73 (neg2 b25) (neg2 b94)
  have b2 : v 2 := u13x0 (d12177 v h) b156 b57 (neg2 b84) (neg2 b158) b17 (neg2 b18) b33 b76 b155 (neg2 b102) b74 (neg2 b94)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  exact u4x4 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58) (neg2 b63)

theorem d12179 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 10 ∨ v 225 ∨ v 251 ∨ v 247 ∨ v 249 ∨ v 245 ∨ v 188 ∨ ¬ v 5 ∨ v 3 ∨ v 187 ∨ v 76 ∨ ¬ v 107 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b37 : v 37 := u9x0 (d11860 v h) b225 b188 b9 (neg2 b10) b185 b3 (neg2 b6) (neg2 b107)
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b14 : ¬ v 14 := u4x1 h.g3.c276 (neg2 b10) (neg2 b37) (neg2 b39)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b216 : ¬ v 216 := u3x1 h.g48.c6816 (neg2 b307) b14
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d12180 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 5 ∨ v 17 ∨ ¬ v 18 ∨ v 76 ∨ v 155 ∨ v 74 ∨ v 19 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b3 : ¬ v 3 := u9x0 (d12172 v h) b17 b76 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b10 : v 10 := u15x0 (d12178 v h) b57 (neg2 b5) b3 b115 b17 (neg2 b18) b76 b155 b74 (neg2 b6) b30 b73 (neg2 b25) (neg2 b94)
  have b2 : ¬ v 2 := u16x0 (d12179 v h) (neg2 b10) b225 b251 b247 b249 b245 b188 (neg2 b5) b3 b187 b76 (neg2 b107) (neg2 b6) b73 (neg2 b94)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b156 : v 156 := u13x1 (d12177 v h) b2 b57 (neg2 b84) (neg2 b158) b17 (neg2 b18) b33 b76 b155 (neg2 b102) b74 (neg2 b94)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g3.c276 (neg2 b10) (neg2 b37) (neg2 b39)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b189 : ¬ v 189 := u3x1 h.g51.c7076 (neg2 b339) b17
  have b199 : ¬ v 199 := u3x1 h.g51.c7078 (neg2 b339) b19
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b68 : v 68 := u7x0 (d8403 v h) b33 b66 (neg2 b34) (neg2 b18) b17 b67
  exact u3x3 h.g23.c3218 (neg2 b116) (neg2 b68) b1

theorem d12181 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b17 : ¬ v 17 := u6x0 (d12171 v h) (neg2 b18) b76 b73 (neg2 b25) (neg2 b232)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b3 : ¬ v 3 := u9x0 (d12172 v h) b17 b76 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b57 : v 57 := u14x0 (d12180 v h) (neg2 b5) b17 (neg2 b18) b76 b155 b74 b19 (neg2 b75) (neg2 b6) b30 b73 (neg2 b25) (neg2 b94)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b59 : v 59 := u5x0 h.g21.c2914 b73 (neg2 b94) b63 b76
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b1 : ¬ v 1 := u4x0 h.g2.c170 (neg2 b5) (neg2 b57) (neg2 b59)
  have b10 : v 10 := u9x6 (d12152 v h) b3 b115 b26 b4 b113 b155 (neg2 b70) b30
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b21 : v 21 := u6x1 (d7558 v h) b17 b76 b68 b74 b66
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d12182 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 2 ∨ ¬ v 116 ∨ ¬ v 10 ∨ v 3 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b18 : ¬ v 18 := u5x0 (d12181 v h) b76 b73 (neg2 b25) (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b21 : v 21 := u6x1 (d7558 v h) b17 b76 b68 b74 b66
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b11 : v 11 := u16x0 (d12011 v h) b2 (neg2 b21) b68 b197 b74 (neg2 b5) b72 (neg2 b84) b187 b223 b3 b33 b73 (neg2 b25) (neg2 b232)
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b21) (neg2 b22)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b230 : ¬ v 230 := u12x0 (d10009 v h) b283 b367 b339 b365 b337 b281 b282 b338 b366 b74 b18
  have b225 : ¬ v 225 := u3x1 h.g51.c7084 (neg2 b340) b17
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b63 : ¬ v 63 := u4x3 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58)
  have b26 : v 26 := u5x0 h.g14.c1623 b69 b30 b31 b72
  have b57 : v 57 := u5x0 h.g20.c2806 b61 (neg2 b94) b63 b68
  exact u4x4 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57) (neg2 b58)

theorem d12183 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 46 ∨ ¬ v 41 ∨ ¬ v 88 ∨ v 72 ∨ v 69 ∨ ¬ v 58 ∨ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b42 : ¬ v 42 := u4x1 h.g8.c729 (neg2 b41) (neg2 b57) (neg2 b58)
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b47 : v 47 := u5x3 h.g17.c2193 b42 b69 b46 (neg2 b88)
  exact u4x4 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41) (neg2 b47)

theorem d12184 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 46 ∨ ¬ v 41 ∨ ¬ v 157 ∨ v 72 ∨ ¬ v 10 ∨ ¬ v 5 ∨ v 69 ∨ v 76 ∨ v 74 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b43 : v 43 := u5x0 h.g18.c2255 b73 b74 b47 b76
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  exact u5x5 h.g19.c2402 b44 b45 b46 b79 b80

theorem d12185 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 116 ∨ ¬ v 10 ∨ v 3 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b18 : ¬ v 18 := u5x0 (d12181 v h) b76 b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b17 : v 17 := u9x0 (d12182 v h) b2 (neg2 b116) (neg2 b10) b3 b76 b73 (neg2 b25) (neg2 b232)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b26 : v 26 := u14x0 (d12184 v h) b46 (neg2 b41) (neg2 b157) b72 (neg2 b10) (neg2 b5) b69 b76 b74 (neg2 b6) b30 b73 (neg2 b25)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b47 : v 47 := u5x3 h.g17.c2193 b42 b69 b46 (neg2 b88)
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b27 : v 27 := u5x0 h.g15.c1704 b73 b30 b31 b76
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  exact u4x4 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58) (neg2 b63)

theorem d12186 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 63 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 76 ∨ ¬ v 58 ∨ v 30 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b31 : ¬ v 31 := u4x1 h.g7.c600 (neg2 b26) (neg2 b58) (neg2 b63)
  exact u5x5 h.g15.c1704 b27 b73 b30 b31 b76

theorem d12187 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 10 ∨ v 3 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b18 : ¬ v 18 := u5x0 (d12181 v h) b76 b73 (neg2 b25) (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b2 : v 2 := u8x0 (d12185 v h) (neg2 b116) (neg2 b10) b3 b76 b73 (neg2 b25) (neg2 b232)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b37 : v 37 := u9x0 (d11860 v h) b225 b188 b9 (neg2 b10) b185 b3 (neg2 b6) (neg2 b107)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b34 : ¬ v 34 := u4x0 h.g8.c684 (neg2 b39) (neg2 b58) (neg2 b63)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b26 : ¬ v 26 := u8x0 (d12186 v h) (neg2 b63) (neg2 b2) (neg2 b5) b76 (neg2 b58) b30 b73
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b57 : ¬ v 57 := u4x2 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b63)
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b80 : v 80 := u4x3 h.g13.c1517 b77 b78 b79
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  exact u16x16 (d12179 v h) (neg2 b2) (neg2 b10) b225 b251 b247 b249 b245 b188 (neg2 b5) b3 b187 b76 (neg2 b107) (neg2 b6) b73 (neg2 b94)

theorem d12188 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 57 ∨ ¬ v 10 ∨ ¬ v 158 ∨ ¬ v 5 ∨ v 156 ∨ v 76 ∨ v 155 ∨ ¬ v 58 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b59 : v 59 := u5x0 h.g21.c2914 b73 (neg2 b94) b63 b76
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b68 : v 68 := u5x4 h.g20.c2806 b57 b61 (neg2 b94) b63
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  exact u3x3 h.g25.c3483 (neg2 b157) (neg2 b68) b2

theorem d12189 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 3 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b18 : ¬ v 18 := u5x0 (d12181 v h) b76 b73 (neg2 b25) (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b116 : ¬ v 116 := u7x0 (d12187 v h) (neg2 b10) b3 b76 b73 (neg2 b25) (neg2 b232)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b26 : v 26 := u9x3 (d12156 v h) (neg2 b115) (neg2 b5) b3 b33 (neg2 b107) (neg2 b6) b30 (neg2 b25)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b63 : v 63 := u12x0 (d12188 v h) b57 (neg2 b10) (neg2 b158) (neg2 b5) b156 b76 b155 (neg2 b58) (neg2 b6) b73 (neg2 b94)
  have b2 : ¬ v 2 := u8x2 (d12186 v h) (neg2 b26) (neg2 b63) (neg2 b5) b76 (neg2 b58) b30 b73
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  exact u3x3 h.g25.c3483 (neg2 b157) (neg2 b68) b2

theorem d12190 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 67 ∨ ¬ v 14 ∨ ¬ v 157 ∨ ¬ v 26 ∨ v 153 ∨ ¬ v 5 ∨ v 114 ∨ v 186 ∨ v 222 ∨ v 76 ∨ ¬ v 58 ∨ ¬ v 107 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b31 : ¬ v 31 := u4x1 h.g7.c600 (neg2 b26) (neg2 b58) (neg2 b63)
  have b59 : ¬ v 59 := u4x2 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b63)
  have b27 : v 27 := u5x0 h.g15.c1704 b73 b30 b31 b76
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b116 : v 116 := u4x1 (d7748 v h) b1 b114 (neg2 b67)
  have b187 : ¬ v 187 := u3x0 h.g28.c3674 (neg2 b67) b1
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b39 : ¬ v 39 := u4x1 h.g8.c684 (neg2 b34) (neg2 b58) (neg2 b63)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d12191 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 26 ∨ v 10 ∨ ¬ v 5 ∨ v 3 ∨ v 156 ∨ v 192 ∨ v 76 ∨ v 155 ∨ v 74 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b71 : ¬ v 71 := u5x3 h.g10.c1096 b3 b10 (neg2 b70) b68
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b67 : v 67 := u5x3 h.g10.c1093 b3 b10 (neg2 b70) b68
  have b63 : ¬ v 63 := u17x0 (d12190 v h) (neg2 b67) (neg2 b14) (neg2 b157) (neg2 b26) b153 (neg2 b5) b114 b186 b222 b76 (neg2 b58) (neg2 b107) (neg2 b6) b30 b73 (neg2 b25)
  have b59 : v 59 := u5x0 h.g21.c2914 b73 (neg2 b94) b63 b76
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b27 : ¬ v 27 := u4x1 h.g7.c596 (neg2 b26) (neg2 b58) (neg2 b59)
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b43 : ¬ v 43 := u7x2 (d12175 v h) (neg2 b59) b71 b72 (neg2 b5) b69 (neg2 b58)
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b41 : ¬ v 41 := u7x2 (d11318 v h) b74 b43 b27 b76 b73 (neg2 b25)
  have b42 : ¬ v 42 := u4x2 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b47)
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  exact u5x5 h.g28.c3722 (neg2 b194) b190 b191 b192 b193

theorem d12192 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 10 ∨ ¬ v 5 ∨ v 3 ∨ v 156 ∨ v 192 ∨ v 76 ∨ v 155 ∨ v 74 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b2 : v 2 := u15x0 (d12191 v h) (neg2 b26) b10 (neg2 b5) b3 b156 b192 b76 b155 b74 (neg2 b6) b30 b73 (neg2 b25) (neg2 b94)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b63 : ¬ v 63 := u8x1 (d12186 v h) (neg2 b26) (neg2 b2) (neg2 b5) b76 (neg2 b58) b30 b73
  exact u5x5 h.g21.c2914 b59 b73 (neg2 b94) b63 b76

theorem d12193 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b18 : ¬ v 18 := u5x0 (d12181 v h) b76 b73 (neg2 b25) (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b10 : ¬ v 10 := u6x0 (d12189 v h) b3 b76 b73 (neg2 b25) (neg2 b232)
  have b26 : ¬ v 26 := u14x0 (d12192 v h) b10 (neg2 b5) b3 b156 b192 b76 b155 b74 (neg2 b6) b30 b73 (neg2 b25) (neg2 b94)
  have b115 : ¬ v 115 := u9x0 (d12156 v h) (neg2 b5) b3 b26 b33 (neg2 b107) (neg2 b6) b30 (neg2 b25)
  have b4 : v 4 := u9x3 (d12152 v h) b3 b115 b26 b113 b155 b10 (neg2 b70) b30
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b326 : v 326 := u12x2 (d12173 v h) b26 b10 (neg2 b116) (neg2 b5) b3 (neg2 b58) (neg2 b70) (neg2 b6) b30 (neg2 b25) (neg2 b94)
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b57 : v 57 := u2x1 (d8073 v h) (neg2 b326)
  exact u4x4 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57) (neg2 b63)

theorem d12194 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 5 ∨ v 10 ∨ v 14 ∨ v 79 ∨ v 78 ∨ ¬ v 70 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b8 : v 8 := u5x0 h.g12.c1261 b10 (neg2 b70) b14 b80
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d12196 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ ¬ v 88 ∨ v 127 ∨ v 20 ∨ ¬ v 8 ∨ ¬ v 7 ∨ v 26 ∨ v 120 ∨ v 118 ∨ ¬ v 58 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b271 : v 271 := u5x4 (d10668 v h) b267 b20 b265 b269
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b44 : v 44 := u5x2 h.g39.c5039 b20 b127 (neg2 b204) b60
  have b42 : v 42 := u3x2 h.g23.c3255 (neg2 b121) (neg2 b88)
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d12197 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 80 ∨ v 26 ∨ v 14 ∨ v 195 ∨ v 159 ∨ v 79 ∨ v 78 ∨ ¬ v 17 ∨ v 49 ∨ v 57 ∨ ¬ v 3 ∨ v 120 ∨ v 156 ∨ v 18 ∨ v 118 ∨ ¬ v 107 ∨ v 197 ∨ v 161 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b8 : v 8 := u5x0 h.g12.c1261 b10 (neg2 b70) b14 b80
  have b5 : ¬ v 5 := u8x1 (d12194 v h) b80 b10 b14 b79 b78 (neg2 b70) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b262 : v 262 := u11x0 (d12196 v h) (neg2 b88) b127 b20 (neg2 b8) (neg2 b7) b26 b120 b118 (neg2 b58) (neg2 b70)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b53 : v 53 := u5x1 h.g19.c2467 b49 b66 b67 (neg2 b92)
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  exact u4x4 h.g9.c766 (neg2 b50) (neg2 b53) (neg2 b58) (neg2 b61)

theorem d12198 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 67 ∨ v 66 ∨ v 5 ∨ v 154 ∨ v 195 ∨ v 49 ∨ v 57 ∨ v 156 ∨ v 18 ∨ v 155 ∨ ¬ v 58 ∨ v 196 ∨ v 197 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b53 : v 53 := u5x1 h.g19.c2467 b49 b66 b67 (neg2 b92)
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  exact u4x4 h.g9.c766 (neg2 b50) (neg2 b53) (neg2 b58) (neg2 b61)

theorem d12199 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 10 ∨ v 154 ∨ ¬ v 7 ∨ v 80 ∨ v 195 ∨ v 79 ∨ v 49 ∨ v 57 ∨ v 156 ∨ v 18 ∨ v 76 ∨ v 197 ∨ v 74 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b158 : ¬ v 158 := u15x0 (d12198 v h) b67 b66 b5 b154 b195 b49 b57 b156 b18 b155 (neg2 b58) b196 b197 (neg2 b94)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b59 : v 59 := u5x0 h.g21.c2914 b73 (neg2 b94) b63 b76
  have b61 : v 61 := u5x1 h.g21.c3043 b60 (neg2 b94) b79 b80
  exact u4x4 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59) (neg2 b61)

theorem d12200 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ ¬ v 5 ∨ v 8 ∨ ¬ v 7 ∨ v 382 ∨ v 354 ∨ v 326 ∨ v 298 ∨ v 27 ∨ v 18 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b204 : v 204 := u5x3 h.g37.c4783 b27 b132 (neg2 b163) b59
  exact u10x10 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)

theorem d12201 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 157 ∨ v 168 ∨ ¬ v 262 ∨ ¬ v 5 ∨ v 21 ∨ ¬ v 7 ∨ v 326 ∨ ¬ v 17 ∨ v 27 ∨ ¬ v 3 ∨ v 18 ∨ ¬ v 58 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b199 : ¬ v 199 := u3x1 h.g50.c6987 (neg2 b328) b59
  have b204 : ¬ v 204 := u3x1 h.g50.c6988 (neg2 b328) b60
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : ¬ v 127 := u5x1 h.g37.c4801 b27 b168 b204 b59
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  exact u2x2 h.g45.c6463 (neg2 b265) b127

theorem d12203 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 3 ∨ v 76 ∨ v 74 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  exact u7x7 (d11318 v h) b74 b43 (neg2 b41) b27 b76 b73 (neg2 b25)

theorem d12205 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ v 262 ∨ v 382 ∨ v 354 ∨ v 326 ∨ v 298 ∨ v 27 ∨ v 18 ∨ ¬ v 58 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  exact u11x11 (d12200 v h) b262 (neg2 b5) b8 (neg2 b7) b382 b354 b326 b298 b27 b18 (neg2 b58)

theorem d12206 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b3 : v 3 := u5x0 (d12193 v h) b76 b73 (neg2 b25) (neg2 b232)
  have b41 : ¬ v 41 := u7x0 (d12203 v h) (neg2 b3) b76 b74 (neg2 b6) b73 (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b195 : ¬ v 195 := u9x0 (d11897 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b159 : ¬ v 159 := u9x0 (d11896 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b17 : v 17 := u9x1 (d12172 v h) (neg2 b3) b76 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b18 : ¬ v 18 := u5x0 (d12181 v h) b76 b73 (neg2 b25) (neg2 b232)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b7 : v 7 := u12x0 (d12039 v h) b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  have b80 : ¬ v 80 := u13x1 (d12038 v h) b114 b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  have b5 : ¬ v 5 := u11x0 (d12205 v h) (neg2 b7) b262 b382 b354 b326 b298 b27 b18 (neg2 b58) (neg2 b6)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b10 : ¬ v 10 := u17x1 (d12199 v h) b5 b154 (neg2 b7) b80 b195 b79 b49 b57 b156 b18 b76 b197 b74 (neg2 b6) b73 (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b31)
  exact u21x21 (d12197 v h) b10 b80 b26 b14 b195 b159 b79 b78 (neg2 b17) b49 b57 (neg2 b3) b120 b156 b18 b118 (neg2 b107) b197 b161 (neg2 b6) (neg2 b232)

theorem d12207 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 158 ∨ v 154 ∨ v 195 ∨ v 49 ∨ v 57 ∨ v 156 ∨ v 18 ∨ v 155 ∨ ¬ v 107 ∨ v 197 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  exact u15x15 (d12198 v h) (neg2 b158) b67 b66 b5 b154 b195 b49 b57 b156 b18 b155 (neg2 b58) b196 b197 (neg2 b94)

theorem d12208 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 157 ∨ ¬ v 262 ∨ v 14 ∨ v 114 ∨ v 326 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 18 ∨ v 33 ∨ v 160 ∨ v 196 ∨ v 74 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b80 : ¬ v 80 := u13x1 (d12038 v h) b114 b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  have b21 : v 21 := u16x5 (d12201 v h) (neg2 b2) (neg2 b157) b168 (neg2 b262) (neg2 b5) (neg2 b7) b326 (neg2 b17) b27 (neg2 b3) b18 (neg2 b58) (neg2 b75) (neg2 b6) (neg2 b94)
  have b10 : v 10 := u8x2 (d12194 v h) b80 (neg2 b5) b14 b79 b78 (neg2 b70) (neg2 b6)
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17) (neg2 b21)

theorem d12209 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 66 ∨ v 67 ∨ v 189 ∨ ¬ v 83 ∨ ¬ v 157 ∨ ¬ v 158 ∨ v 49 ∨ v 57 ∨ v 33 ∨ ¬ v 58 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b34 : ¬ v 34 := u4x0 h.g8.c682 (neg2 b37) (neg2 b58) (neg2 b61)
  have b50 : ¬ v 50 := u4x0 h.g9.c766 (neg2 b53) (neg2 b58) (neg2 b61)
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d12210 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 157 ∨ ¬ v 262 ∨ v 14 ∨ v 114 ∨ v 326 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 18 ∨ v 33 ∨ v 160 ∨ v 196 ∨ v 74 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b7 : v 7 := u12x0 (d12039 v h) b160 b196 b74 b78 (neg2 b6) (neg2 b2) (neg2 b3) b33 b73 (neg2 b25) (neg2 b94)
  exact u21x21 (d12208 v h) (neg2 b2) (neg2 b7) (neg2 b5) (neg2 b157) (neg2 b262) b14 b114 b326 b78 (neg2 b17) (neg2 b3) b18 b33 b160 b196 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)

theorem d12211 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 66 ∨ v 2 ∨ v 1 ∨ ¬ v 157 ∨ ¬ v 158 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 33 ∨ ¬ v 58 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b186 : ¬ v 186 := u3x0 h.g28.c3672 (neg2 b94) b57
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3687 (neg2 b88) b41
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  exact u12x12 (d12209 v h) b2 b66 b67 b189 (neg2 b83) (neg2 b157) (neg2 b158) b49 b57 b33 (neg2 b58) (neg2 b94)

theorem d12212 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 2 ∨ ¬ v 94 ∨ v 1 ∨ ¬ v 157 ∨ ¬ v 158 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 33 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b88 : ¬ v 88 := u12x0 (d12211 v h) b66 b2 b1 (neg2 b157) (neg2 b158) b41 b49 b57 b33 (neg2 b58) (neg2 b94)
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d12213 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b18 : ¬ v 18 := u5x0 (d12181 v h) b76 b73 (neg2 b25) (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b3 : v 3 := u5x0 (d12193 v h) b76 b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b17 : v 17 := u9x1 (d12172 v h) (neg2 b3) b76 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b195 : ¬ v 195 := u9x0 (d11897 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b41 : ¬ v 41 := u7x0 (d12203 v h) (neg2 b3) b76 b74 (neg2 b6) b73 (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b262 : v 262 := u5x0 (d12206 v h) b76 b73 (neg2 b25) (neg2 b232)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b5 : v 5 := u12x0 (d12207 v h) (neg2 b158) b154 b195 b49 b57 b156 b18 b155 (neg2 b107) b197 (neg2 b232)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b2 : ¬ v 2 := u20x0 (d12210 v h) (neg2 b5) (neg2 b157) (neg2 b262) b14 b114 b326 b78 (neg2 b17) (neg2 b3) b18 b33 b160 b196 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  exact u11x11 (d12212 v h) b66 b2 (neg2 b94) b1 (neg2 b157) (neg2 b158) b41 b49 b57 b33 (neg2 b58)

theorem d12214 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 157 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 74 ∨ ¬ v 6 ∨ v 30 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b47 : v 47 := u5x3 h.g18.c2256 b43 b73 b74 (neg2 b88)
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  exact u5x5 h.g14.c1650 b26 (neg2 b77) b30 b31 b72

theorem d12215 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 2 ∨ v 33 ∨ v 49 ∨ v 57 ∨ ¬ v 158 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b76 : v 76 := u4x0 (d12213 v h) b73 (neg2 b25) (neg2 b232)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b18 : v 18 := u6x0 (d12146 v h) b154 (neg2 b158) (neg2 b76) b155 (neg2 b75)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b41 : v 41 := u11x6 (d12212 v h) b66 b2 (neg2 b94) b1 (neg2 b157) (neg2 b158) b49 b57 b33 (neg2 b58)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b3 : ¬ v 3 := u10x0 (d12214 v h) (neg2 b41) (neg2 b157) (neg2 b18) (neg2 b17) b74 (neg2 b6) b30 b73 (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b115 : ¬ v 115 := u9x0 (d12156 v h) (neg2 b5) b3 b26 b33 (neg2 b107) (neg2 b6) b30 (neg2 b25)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b10 : v 10 := u12x1 (d12173 v h) b26 b326 (neg2 b116) (neg2 b5) b3 (neg2 b58) (neg2 b70) (neg2 b6) b30 (neg2 b25) (neg2 b94)
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b43 : v 43 := u5x0 h.g18.c2256 b73 b74 b47 (neg2 b88)
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  exact u5x5 h.g18.c2385 b44 b45 b78 b79 (neg2 b88)

theorem d12216 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 67 ∨ ¬ v 156 ∨ v 26 ∨ v 33 ∨ v 1 ∨ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b115 : ¬ v 115 := u9x0 (d12156 v h) (neg2 b5) b3 b26 b33 (neg2 b107) (neg2 b6) b30 (neg2 b25)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b10 : v 10 := u12x1 (d12173 v h) b26 b326 (neg2 b116) (neg2 b5) b3 (neg2 b58) (neg2 b70) (neg2 b6) b30 (neg2 b25) (neg2 b94)
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  exact u3x3 h.g25.c3476 (neg2 b156) (neg2 b71) b4

theorem d12217 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 33 ∨ v 49 ∨ v 57 ∨ ¬ v 158 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b76 : v 76 := u4x0 (d12213 v h) b73 (neg2 b25) (neg2 b232)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b18 : v 18 := u6x0 (d12146 v h) b154 (neg2 b158) (neg2 b76) b155 (neg2 b75)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b157 : ¬ v 157 := u9x0 (d12215 v h) b2 b33 b49 b57 (neg2 b158) b73 (neg2 b25) (neg2 b232)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b3 : v 3 := u10x0 (d12216 v h) b67 (neg2 b156) b26 b33 b1 b57 b73 (neg2 b25) (neg2 b232)
  have b82 : v 82 := u9x1 (d11928 v h) (neg2 b76) (neg2 b75) (neg2 b6) (neg2 b3) b81 b73 (neg2 b25) (neg2 b232)
  have b159 : ¬ v 159 := u9x0 (d11896 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b35 : v 35 := u3x2 h.g31.c3968 (neg2 b232) (neg2 b82)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b59 : ¬ v 59 := u4x3 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b124 : ¬ v 124 := u3x0 h.g23.c3274 (neg2 b94) b59
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  exact u2x2 h.g45.c6463 (neg2 b265) b127

theorem d12218 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 2 ∨ v 33 ∨ v 49 ∨ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b76 : v 76 := u4x0 (d12213 v h) b73 (neg2 b25) (neg2 b232)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b3 : ¬ v 3 := u14x1 (d12167 v h) (neg2 b2) b78 b114 (neg2 b18) b33 b160 b196 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b41 : v 41 := u5x2 h.g33.c4202 b3 b33 b49 b57
  have b115 : ¬ v 115 := u9x0 (d12156 v h) (neg2 b5) b3 b26 b33 (neg2 b107) (neg2 b6) b30 (neg2 b25)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b124 : ¬ v 124 := u3x0 h.g23.c3274 (neg2 b94) b59
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b46 : v 46 := u5x2 h.g17.c2192 b42 b69 b47 b72
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b212 : v 212 := u8x0 (d11762 v h) b308 b3 (neg2 b163) b326 (neg2 b58) (neg2 b6) (neg2 b94)
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b210 : v 210 := u4x2 h.g30.c3838 (neg2 b212) b209 b211
  exact u3x3 h.g29.c3825 (neg2 b210) (neg2 b75) b22

theorem d12219 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 49 ∨ v 57 ∨ ¬ v 158 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b76 : v 76 := u4x0 (d12213 v h) b73 (neg2 b25) (neg2 b232)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b2 : v 2 := u8x0 (d12217 v h) b33 b49 b57 (neg2 b158) b73 (neg2 b25) (neg2 b232)
  have b18 : ¬ v 18 := u8x0 (d12218 v h) (neg2 b2) b33 b49 b57 b73 (neg2 b25) (neg2 b232)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  exact u3x3 h.g23.c3274 (neg2 b124) (neg2 b94) b59

theorem d12220 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 2 ∨ v 27 ∨ ¬ v 35 ∨ v 51 ∨ v 3 ∨ ¬ v 33 ∨ v 49 ∨ v 57 ∨ ¬ v 158 ∨ v 198 ∨ v 196 ∨ v 197 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b235 : ¬ v 235 := u12x3 (d11751 v h) b49 b51 b196 b266 b197 b198 b3 b27 (neg2 b35) b57 (neg2 b33)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d12221 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 18 ∨ v 3 ∨ ¬ v 33 ∨ v 71 ∨ v 57 ∨ ¬ v 17 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : v 40 := u9x5 (d11720 v h) b71 (neg2 b32) b3 (neg2 b18) (neg2 b17) b57 (neg2 b25) (neg2 b33)
  exact u4x4 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33) (neg2 b40)

theorem d12222 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 71 ∨ v 3 ∨ ¬ v 33 ∨ ¬ v 17 ∨ v 57 ∨ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  exact u8x8 (d12221 v h) (neg2 b32) (neg2 b18) b3 (neg2 b33) b71 b57 (neg2 b17) (neg2 b25)

theorem d12223 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 57 ∨ ¬ v 158 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b76 : v 76 := u4x0 (d12213 v h) b73 (neg2 b25) (neg2 b232)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b33 : v 33 := u7x0 (d12219 v h) b49 b57 (neg2 b158) b73 (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u9x0 (d11767 v h) b19 b30 (neg2 b17) b73 (neg2 b25) (neg2 b33) (neg2 b232) (neg2 b102)
  have b51 : ¬ v 51 := u10x7 (d11771 v h) b30 b3 b19 (neg2 b17) b73 (neg2 b25) (neg2 b33) (neg2 b232) (neg2 b102)
  have b90 : ¬ v 90 := u3x1 h.g31.c3970 (neg2 b232) b51
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b116 : ¬ v 116 := u3x0 h.g23.c3223 (neg2 b92) b49
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b18 : ¬ v 18 := u8x0 (d12222 v h) b71 b3 (neg2 b33) (neg2 b17) b57 b30 (neg2 b25)
  have b154 : v 154 := u6x1 (d12146 v h) b18 (neg2 b158) (neg2 b76) b155 (neg2 b75)
  have b2 : ¬ v 2 := u13x1 (d12220 v h) b18 b27 (neg2 b35) b51 b3 (neg2 b33) b49 b57 (neg2 b158) b198 b196 b197
  exact u2x2 (d7946 v h) (neg2 b154) b2

end Cached8101.EightSquare
