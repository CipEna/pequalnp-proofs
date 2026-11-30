import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup14

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d12224 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 225 ∨ v 38 ∨ v 222 ∨ v 3 ∨ ¬ v 41 ∨ ¬ v 33 ∨ v 57 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b72 : v 72 := u7x1 (d11198 v h) b71 (neg2 b41) b69 b38 (neg2 b25) (neg2 b33)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d12225 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 33 ∨ v 57 ∨ ¬ v 158 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u6x0 (d12223 v h) b57 (neg2 b158) b73 (neg2 b25) (neg2 b232)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b76 : v 76 := u4x0 (d12213 v h) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b154 : v 154 := u6x1 (d12146 v h) b18 (neg2 b158) (neg2 b76) b155 (neg2 b75)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b3 : ¬ v 3 := u9x0 (d11767 v h) b19 b30 (neg2 b17) b73 (neg2 b25) (neg2 b33) (neg2 b232) (neg2 b102)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b62 : v 62 := u5x4 h.g42.c5746 b30 b38 b46 b54
  have b11 : ¬ v 11 := u4x1 h.g2.c179 (neg2 b2) (neg2 b58) (neg2 b62)
  have b225 : v 225 := u5x4 h.g41.c5483 b11 b38 b153 b54
  have b115 : ¬ v 115 := u9x0 (d12224 v h) (neg2 b225) b38 b222 b3 (neg2 b41) (neg2 b33) b57 (neg2 b25)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b71 : v 71 := u7x0 (d11198 v h) b72 (neg2 b41) b69 b38 (neg2 b25) (neg2 b33)
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d12227 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 71 ∨ v 50 ∨ v 34 ∨ v 3 ∨ v 221 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  exact u7x7 (d11320 v h) (neg2 b71) b221 b50 b34 b224 b116 b3

theorem d12228 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 3 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 57 ∨ v 30 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b71 : v 71 := u8x1 (d12222 v h) (neg2 b18) b3 (neg2 b33) (neg2 b17) b57 b30 (neg2 b25)
  have b72 : ¬ v 72 := u6x0 (d12227 v h) (neg2 b71) b50 b34 b3 b221
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b38 : v 38 := u5x2 h.g15.c1867 b34 b69 b39 b72
  have b54 : v 54 := u5x2 h.g19.c2517 b50 b69 b55 b72
  exact u4x4 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49) (neg2 b54)

theorem d12229 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ ¬ v 33 ∨ v 198 ∨ v 196 ∨ v 197 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b35 : v 35 := u5x4 (d11454 v h) (neg2 b113) b197 b196 b198
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  exact u2x2 (d7954 v h) (neg2 b195) b5

theorem d12230 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 57 ∨ ¬ v 158 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u6x0 (d12223 v h) b57 (neg2 b158) b73 (neg2 b25) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b76 : v 76 := u4x0 (d12213 v h) b73 (neg2 b25) (neg2 b232)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b18 : v 18 := u7x0 (d12225 v h) (neg2 b33) b57 (neg2 b158) b73 (neg2 b25) (neg2 b232)
  have b113 : ¬ v 113 := u5x0 (d12229 v h) (neg2 b33) b198 b196 b197
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b3 : ¬ v 3 := u9x0 (d11767 v h) b19 b30 (neg2 b17) b73 (neg2 b25) (neg2 b33) (neg2 b232) (neg2 b102)
  exact u8x8 (d12228 v h) (neg2 b17) b3 (neg2 b18) (neg2 b33) (neg2 b49) b57 b30 (neg2 b25)

theorem d12231 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 5 ∨ v 3 ∨ v 33 ∨ ¬ v 49 ∨ v 57 ∨ ¬ v 158 ∨ ¬ v 76 ∨ ¬ v 107 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 30 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b236 : ¬ v 236 := u2x0 h.g31.c3988 b93
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b115 : ¬ v 115 := u9x0 (d12156 v h) (neg2 b5) b3 b26 b33 (neg2 b107) (neg2 b6) b30 (neg2 b25)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b10 : v 10 := u12x1 (d12173 v h) b26 b326 (neg2 b116) (neg2 b5) b3 (neg2 b58) (neg2 b70) (neg2 b6) b30 (neg2 b25) (neg2 b94)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b1 : ¬ v 1 := u11x0 (d12157 v h) (neg2 b71) (neg2 b31) b72 (neg2 b5) b3 b326 (neg2 b58) (neg2 b6) (neg2 b25) (neg2 b94)
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b54 : v 54 := u5x2 h.g19.c2517 b50 b69 b55 b72
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b22 : ¬ v 22 := u4x1 h.g5.c453 (neg2 b17) (neg2 b49) (neg2 b54)
  have b37 : v 37 := u9x0 (d11860 v h) b225 b188 b9 (neg2 b10) b185 b3 (neg2 b6) (neg2 b107)
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b77 : ¬ v 77 := u10x0 (d11506 v h) b138 b210 b174 b246 b175 b211 b139 b247 b30
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b36 : v 36 := u5x0 h.g16.c2006 b77 b78 b79 (neg2 b84)
  have b8 : ¬ v 8 := u4x0 h.g3.c271 (neg2 b10) (neg2 b36) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b238 : ¬ v 238 := u3x0 h.g31.c4006 (neg2 b71) b8
  have b240 : v 240 := u5x4 h.g36.c4597 b26 b34 (neg2 b158) b50
  exact u5x5 h.g32.c4020 (neg2 b240) b236 b237 b238 b239

theorem d12232 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 57 ∨ ¬ v 158 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b76 : v 76 := u4x0 (d12213 v h) b73 (neg2 b25) (neg2 b232)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u6x0 (d12230 v h) b57 (neg2 b158) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b49 : v 49 := u6x0 (d12223 v h) b57 (neg2 b158) b73 (neg2 b25) (neg2 b232)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b18 : ¬ v 18 := u14x0 (d12231 v h) (neg2 b5) b3 b33 (neg2 b49) b57 (neg2 b158) (neg2 b76) (neg2 b107) (neg2 b75) (neg2 b6) b30 (neg2 b25) (neg2 b94)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b154 : v 154 := u6x1 (d12146 v h) b18 (neg2 b158) (neg2 b76) b155 (neg2 b75)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b124 : ¬ v 124 := u3x0 h.g23.c3274 (neg2 b94) b59
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b12 : v 12 := u5x0 h.g41.c5528 b122 b46 b54 b230
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b43 : v 43 := u3x2 h.g28.c3729 (neg2 b195) (neg2 b85)
  have b27 : ¬ v 27 := u4x1 h.g6.c534 (neg2 b25) (neg2 b41) (neg2 b43)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b77 : ¬ v 77 := u3x1 h.g28.c3727 (neg2 b195) b27
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b8 : ¬ v 8 := u4x0 h.g2.c216 (neg2 b12) (neg2 b20) (neg2 b22)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  exact u5x5 h.g38.c4959 b8 b122 b44 b52 b230

theorem d12233 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 158 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b76 : v 76 := u4x0 (d12213 v h) b73 (neg2 b25) (neg2 b232)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b33 : ¬ v 33 := u6x0 (d12230 v h) b57 (neg2 b158) b73 (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b3 : v 3 := u6x0 (d12232 v h) b57 (neg2 b158) b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b82 : v 82 := u9x1 (d11928 v h) (neg2 b76) (neg2 b75) (neg2 b6) (neg2 b3) b81 b73 (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b35 : v 35 := u3x2 h.g31.c3968 (neg2 b232) (neg2 b82)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b195 : ¬ v 195 := u9x0 (d11897 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b159 : ¬ v 159 := u9x0 (d11896 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b59 : ¬ v 59 := u4x3 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b124 : ¬ v 124 := u3x0 h.g23.c3274 (neg2 b94) b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  exact u2x2 h.g45.c6463 (neg2 b265) b127

theorem d12234 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 34 ∨ ¬ v 35 ∨ v 27 ∨ ¬ v 3 ∨ v 26 ∨ ¬ v 158 ∨ v 155 ∨ ¬ v 107 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b5 : v 5 := u2x1 (d7947 v h) (neg2 b159)
  have b77 : ¬ v 77 := u3x1 h.g26.c3495 (neg2 b159) b27
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b80 : v 80 := u4x3 h.g13.c1517 b77 b78 b79
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d12235 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 158 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : v 57 := u5x0 (d12233 v h) (neg2 b158) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u4x2 (d11564 v h) (neg2 b57) b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b76 : v 76 := u4x0 (d12213 v h) b73 (neg2 b25) (neg2 b232)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b82 : v 82 := u9x1 (d11928 v h) (neg2 b76) (neg2 b75) (neg2 b6) (neg2 b3) b81 b73 (neg2 b25) (neg2 b232)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b35 : v 35 := u3x2 h.g31.c3968 (neg2 b232) (neg2 b82)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b124 : ¬ v 124 := u3x0 h.g23.c3274 (neg2 b94) b59
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u10x0 (d12234 v h) (neg2 b34) (neg2 b35) b27 (neg2 b3) b26 (neg2 b158) b155 (neg2 b107) (neg2 b6)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b5 : v 5 := u2x1 (d7954 v h) (neg2 b195)
  have b77 : ¬ v 77 := u3x1 h.g28.c3727 (neg2 b195) b27
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b80 : v 80 := u4x3 h.g13.c1517 b77 b78 b79
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b31 : v 31 := u5x3 h.g15.c1705 b27 b73 b30 (neg2 b80)
  have b18 : v 18 := u6x0 (d12146 v h) b154 (neg2 b158) (neg2 b76) b155 (neg2 b75)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b64 : v 64 := u5x4 h.g21.c2916 b59 b73 (neg2 b94) b63
  have b40 : v 40 := u5x4 h.g17.c2016 b36 b77 (neg2 b82) b79
  exact u4x4 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b58) (neg2 b64)

theorem d12236 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b76 : v 76 := u4x0 (d12213 v h) b73 (neg2 b25) (neg2 b232)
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
  have b57 : v 57 := u5x0 (d12233 v h) (neg2 b158) b73 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u4x2 (d11564 v h) (neg2 b57) b73 (neg2 b25)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b3 : ¬ v 3 := u5x0 (d12235 v h) (neg2 b158) b73 (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b115 : ¬ v 115 := u9x0 (d12156 v h) (neg2 b5) b3 b26 b33 (neg2 b107) (neg2 b6) b30 (neg2 b25)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b154 : v 154 := u6x1 (d12146 v h) b18 (neg2 b158) (neg2 b76) b155 (neg2 b75)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b42 : ¬ v 42 := u4x1 h.g8.c729 (neg2 b41) (neg2 b57) (neg2 b58)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u5x5 h.g17.c2192 b42 b69 b46 b47 b72

theorem d12237 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b158 : ¬ v 158 := u4x0 (d12236 v h) b73 (neg2 b25) (neg2 b232)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b76 : v 76 := u4x0 (d12213 v h) b73 (neg2 b25) (neg2 b232)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b33 : ¬ v 33 := u4x2 (d11564 v h) (neg2 b57) b73 (neg2 b25)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b124 : ¬ v 124 := u3x0 h.g23.c3274 (neg2 b94) b59
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b82 : v 82 := u9x1 (d11928 v h) (neg2 b76) (neg2 b75) (neg2 b6) (neg2 b3) b81 b73 (neg2 b25) (neg2 b232)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b35 : v 35 := u3x2 h.g31.c3968 (neg2 b232) (neg2 b82)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d12238 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b30 : ¬ v 30 := u4x0 (d12048 v h) b73 (neg2 b25) (neg2 b232)
  have b6 : v 6 := u4x0 (d12094 v h) b73 (neg2 b25) (neg2 b232)
  have b75 : v 75 := u4x0 (d12097 v h) b73 (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x0 (d12154 v h) b73 (neg2 b25) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b76 : v 76 := u4x0 (d12213 v h) b73 (neg2 b25) (neg2 b232)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b158 : ¬ v 158 := u4x0 (d12236 v h) b73 (neg2 b25) (neg2 b232)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d12237 v h) b73 (neg2 b25) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b159 : ¬ v 159 := u9x0 (d11896 v h) b114 b78 (neg2 b3) (neg2 b6) b74 b113 b73 (neg2 b25)
  have b33 : ¬ v 33 := u9x6 (d11767 v h) (neg2 b3) b19 b30 (neg2 b17) b73 (neg2 b25) (neg2 b232) (neg2 b102)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b18 : ¬ v 18 := u14x4 (d12167 v h) (neg2 b2) (neg2 b3) b78 b114 b33 b160 b196 b74 (neg2 b75) (neg2 b6) b73 (neg2 b25) (neg2 b94)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d12239 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 198 ∨ v 162 ∨ v 126 ∨ v 197 ∨ v 161 ∨ v 125 ∨ v 123 ∨ v 159 ∨ v 195 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b59 : v 59 := u3x2 h.g23.c3274 (neg2 b124) (neg2 b94)
  have b35 : v 35 := u3x2 h.g31.c3968 (neg2 b232) (neg2 b82)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  exact u4x4 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58) (neg2 b59)

theorem d12240 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 75 ∨ v 78 ∨ v 19 ∨ ¬ v 3 ∨ ¬ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b20 : v 20 := u5x0 h.g13.c1467 (neg2 b73) b78 (neg2 b75) (neg2 b76)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b102 : ¬ v 102 := u11x0 (d12239 v h) b198 b162 b126 b197 b161 b125 b123 b159 b195 (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b109 : v 109 := u4x3 (d9175 v h) b102 b110 b106
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  exact u3x3 h.g22.c3162 (neg2 b109) (neg2 b69) b8

theorem d12241 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 106 ∨ v 110 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b109 : v 109 := u4x3 (d9175 v h) b102 b110 b106
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b20 : v 20 := u3x2 h.g22.c3163 (neg2 b109) (neg2 b73)
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d12242 (v : Nat → Prop) (h : Inputs v) : v 126 ∨ v 162 ∨ v 12 ∨ v 60 ∨ v 79 ∨ v 8 ∨ v 197 ∨ v 161 ∨ v 125 ∨ ¬ v 102 ∨ v 123 ∨ v 159 ∨ v 195 ∨ v 27 ∨ ¬ v 6 ∨ v 326 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b126 : ¬ v 126 := fun z => rejected (Or.inl z)
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b198 : v 198 := u11x1 (d12239 v h) (neg2 b102) b162 b126 b197 b161 b125 b123 b159 b195 (neg2 b232)
  have b80 : ¬ v 80 := u3x1 h.g29.c3751 (neg2 b198) b27
  have b61 : v 61 := u5x1 h.g21.c3043 b60 (neg2 b94) b79 b80
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b124 : ¬ v 124 := u3x0 h.g23.c3274 (neg2 b94) b59
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  exact u2x2 h.g50.c6976 (neg2 b327) b176

theorem d12243 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 10 ∨ v 80 ∨ ¬ v 126 ∨ v 79 ∨ v 78 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b126 : v 126 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b35 : v 35 := u3x2 h.g29.c3752 (neg2 b198) (neg2 b84)
  have b51 : v 51 := u3x2 h.g24.c3289 (neg2 b126) (neg2 b92)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b53 : ¬ v 53 := u4x3 h.g3.c323 (neg2 b6) (neg2 b10) (neg2 b51)
  have b36 : v 36 := u5x0 h.g17.c2060 b37 b78 b79 (neg2 b84)
  have b52 : v 52 := u5x0 h.g20.c2709 b53 b78 b79 b80
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d12244 (v : Nat → Prop) (h : Inputs v) : v 162 ∨ v 12 ∨ v 154 ∨ v 18 ∨ ¬ v 2 ∨ v 79 ∨ ¬ v 7 ∨ v 8 ∨ ¬ v 75 ∨ ¬ v 102 ∨ v 123 ∨ v 159 ∨ v 195 ∨ v 27 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : ¬ v 162 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b126 : v 126 := u17x0 (d12242 v h) b162 b12 b60 b79 b8 b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b6) b326 (neg2 b232)
  have b80 : ¬ v 80 := u3x1 h.g24.c3287 (neg2 b126) b27
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b198 : ¬ v 198 := u7x0 (d12243 v h) (neg2 b10) b80 (neg2 b126) b79 b78 (neg2 b6)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b262 : v 262 := u11x2 (d12205 v h) (neg2 b5) (neg2 b7) b382 b354 b326 b298 b27 b18 (neg2 b58) (neg2 b6)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  exact u16x16 (d12201 v h) (neg2 b2) (neg2 b157) b168 (neg2 b262) (neg2 b5) b21 (neg2 b7) b326 (neg2 b17) b27 (neg2 b3) b18 (neg2 b58) (neg2 b75) (neg2 b6) (neg2 b94)

theorem d12246 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 10 ∨ v 80 ∨ ¬ v 22 ∨ ¬ v 2 ∨ v 72 ∨ v 79 ∨ v 69 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 76 ∨ v 74 ∨ v 78 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b38 : ¬ v 38 := u4x3 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b39 : v 39 := u5x3 h.g15.c1867 b34 b69 b38 b72
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  exact u4x4 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36) (neg2 b39)

theorem d12247 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 72 ∨ ¬ v 107 ∨ v 79 ∨ v 69 ∨ ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 75 ∨ v 27 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 3 ∨ ¬ v 73 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b76 : ¬ v 76 := u7x0 (d12240 v h) (neg2 b75) b78 b19 (neg2 b3) (neg2 b73) (neg2 b232)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b102 : v 102 := u4x0 (d12241 v h) b106 b110 (neg2 b73)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b162 : v 162 := u19x0 (d12244 v h) b12 b154 b18 (neg2 b2) b79 (neg2 b7) b8 (neg2 b75) (neg2 b102) b123 b159 b195 b27 (neg2 b6) b57 (neg2 b3) (neg2 b17) (neg2 b232)
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b35 : ¬ v 35 := u14x0 (d12246 v h) (neg2 b10) b80 (neg2 b22) (neg2 b2) b72 b79 b69 (neg2 b7) (neg2 b20) b76 b74 b78 (neg2 b6)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d12248 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 10 ∨ v 2 ∨ v 72 ∨ v 69 ∨ ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 75 ∨ v 155 ∨ ¬ v 58 ∨ v 57 ∨ ¬ v 3 ∨ ¬ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b67 : ¬ v 67 := u5x3 h.g9.c807 b2 b69 b11 b72
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b46 : v 46 := u5x2 h.g41.c5525 b12 b122 (neg2 b212) b230
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  exact u4x4 h.g5.c440 (neg2 b20) (neg2 b22) (neg2 b44) (neg2 b46)

theorem d12249 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 336 ∨ v 248 ∨ v 240 ∨ v 26 ∨ v 334 ∨ ¬ v 262 ∨ v 72 ∨ v 69 ∨ ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b132 : v 132 := u5x1 h.g42.c5669 b30 b168 (neg2 b212) b240
  have b333 : v 333 := u5x1 h.g51.c7058 (neg2 b71) b334 b335 b336
  exact u3x3 h.g51.c7030 (neg2 b333) (neg2 b132) b8

theorem d12250 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 240 ∨ v 59 ∨ v 29 ∨ ¬ v 10 ∨ v 168 ∨ v 27 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u5x1 h.g38.c4828 b27 b168 b204 b59
  have b37 : v 37 := u5x1 h.g41.c5395 b29 b168 b204 b240
  exact u4x4 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35) (neg2 b37)

theorem d12251 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 334 ∨ v 2 ∨ v 72 ∨ v 250 ∨ ¬ v 107 ∨ v 79 ∨ v 69 ∨ ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 75 ∨ v 155 ∨ ¬ v 58 ∨ ¬ v 70 ∨ v 78 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 3 ∨ ¬ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b236 : ¬ v 236 := u2x0 h.g31.c3988 b93
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b18 : v 18 := u14x0 (d12248 v h) (neg2 b10) b2 b72 b69 (neg2 b7) (neg2 b20) (neg2 b75) b155 (neg2 b58) b57 (neg2 b3) (neg2 b73) (neg2 b94)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b61 : v 61 := u5x1 h.g21.c3043 b60 (neg2 b94) b79 b80
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b96 : ¬ v 96 := u3x1 h.g26.c3522 (neg2 b162) b59
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b22 : ¬ v 22 := u14x0 (d12249 v h) b336 b248 b240 b26 b334 (neg2 b262) b72 b69 (neg2 b7) (neg2 b20) (neg2 b3) (neg2 b17) (neg2 b25)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b204 : v 204 := u8x0 (d12250 v h) b240 b59 b29 (neg2 b10) b168 b27 (neg2 b6)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b44 : v 44 := u5x2 h.g38.c4958 b8 b122 (neg2 b204) b60
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b139 : v 139 := u4x3 h.g24.c3374 (neg2 b140) b137 b138
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  exact u3x3 h.g24.c3371 (neg2 b139) (neg2 b88) b46

theorem d12252 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 240 ∨ v 66 ∨ v 2 ∨ v 72 ∨ v 213 ∨ v 141 ∨ ¬ v 107 ∨ v 14 ∨ v 200 ∨ v 79 ∨ v 69 ∨ ¬ v 7 ∨ v 201 ∨ ¬ v 20 ∨ ¬ v 75 ∨ v 155 ∨ ¬ v 58 ∨ v 78 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 3 ∨ ¬ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b141 : ¬ v 141 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b18 : v 18 := u14x0 (d12248 v h) (neg2 b10) b2 b72 b69 (neg2 b7) (neg2 b20) (neg2 b75) b155 (neg2 b58) b57 (neg2 b3) (neg2 b73) (neg2 b94)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b61 : v 61 := u5x1 h.g21.c3043 b60 (neg2 b94) b79 b80
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b204 : v 204 := u8x0 (d12250 v h) b240 b59 b29 (neg2 b10) b168 b27 (neg2 b6)
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b44 : v 44 := u5x2 h.g38.c4958 b8 b122 (neg2 b204) b60
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b41 : ¬ v 41 := u4x2 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b44)
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b156 : ¬ v 156 := u12x0 (d12168 v h) b69 b213 b14 b4 (neg2 b3) b249 b26 b141 (neg2 b107) (neg2 b6) b30
  have b202 : ¬ v 202 := u3x0 h.g29.c3774 (neg2 b71) b8
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b203 : v 203 := u5x4 h.g29.c3788 (neg2 b204) b200 b201 b202
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b92 : v 92 := u2x1 h.g29.c3780 (neg2 b203)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d12253 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 162 ∨ v 197 ∨ v 161 ∨ v 125 ∨ ¬ v 102 ∨ v 123 ∨ v 159 ∨ v 195 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  exact u11x11 (d12239 v h) (neg2 b102) b198 b162 b126 b197 b161 b125 b123 b159 b195 (neg2 b232)

theorem d12254 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 20 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b102 : v 102 := u4x0 (d12241 v h) b106 b110 (neg2 b73)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b76 : ¬ v 76 := u7x0 (d12240 v h) (neg2 b75) b78 b19 (neg2 b3) (neg2 b73) (neg2 b232)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b236 : ¬ v 236 := u2x0 h.g31.c3988 b93
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b69 : ¬ v 69 := u3x1 h.g22.c3162 (neg2 b109) b8
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b200 : ¬ v 200 := u3x0 h.g29.c3760 (neg2 b77) b28
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  have b177 : ¬ v 177 := u3x0 h.g27.c3610 (neg2 b73) b23
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  have b2 : ¬ v 2 := u14x0 (d12247 v h) b72 (neg2 b107) b79 b69 (neg2 b7) (neg2 b20) (neg2 b75) b27 (neg2 b6) b57 (neg2 b3) (neg2 b73) (neg2 b232)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b162 : ¬ v 162 := u21x0 (d12251 v h) b334 b2 b72 b250 (neg2 b107) b79 b69 (neg2 b7) (neg2 b20) (neg2 b75) b155 (neg2 b58) (neg2 b70) b78 (neg2 b6) b57 (neg2 b3) (neg2 b73) (neg2 b25) (neg2 b94)
  have b80 : ¬ v 80 := u11x0 (d12253 v h) b162 b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b240 : v 240 := u25x1 (d12252 v h) b80 b66 b2 b72 b213 b141 (neg2 b107) b14 b200 b79 b69 (neg2 b7) b201 (neg2 b20) (neg2 b75) b155 (neg2 b58) b78 (neg2 b6) b57 (neg2 b3) (neg2 b73) (neg2 b25) (neg2 b94)
  have b18 : v 18 := u14x0 (d12248 v h) (neg2 b10) b2 b72 b69 (neg2 b7) (neg2 b20) (neg2 b75) b155 (neg2 b58) b57 (neg2 b3) (neg2 b73) (neg2 b94)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b61 : v 61 := u5x1 h.g21.c3043 b60 (neg2 b94) b79 b80
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b239 : v 239 := u5x4 h.g32.c4020 (neg2 b240) b236 b237 b238
  have b96 : v 96 := u2x1 h.g32.c4012 (neg2 b239)
  have b126 : ¬ v 126 := u3x0 h.g24.c3290 (neg2 b96) b59
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  exact u11x11 (d12239 v h) (neg2 b102) b198 b162 b126 b197 b161 b125 b123 b159 b195 (neg2 b232)

theorem d12255 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 197 ∨ v 161 ∨ v 125 ∨ ¬ v 102 ∨ v 123 ∨ v 159 ∨ v 195 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  exact u11x11 (d12253 v h) (neg2 b80) b162 b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)

theorem d12256 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 7 ∨ v 1 ∨ ¬ v 5 ∨ ¬ v 14 ∨ v 77 ∨ ¬ v 111 ∨ v 80 ∨ v 76 ∨ v 197 ∨ v 161 ∨ v 125 ∨ ¬ v 102 ∨ v 123 ∨ v 159 ∨ v 195 ∨ v 74 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b61 : v 61 := u5x1 h.g20.c2801 b57 (neg2 b94) b67 (neg2 b96)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b37 : v 37 := u5x1 h.g16.c1981 b35 b74 (neg2 b83) b76
  have b60 : ¬ v 60 := u4x2 h.g8.c691 (neg2 b36) (neg2 b37) (neg2 b61)
  have b63 : v 63 := u5x3 h.g21.c2995 b60 b77 (neg2 b94) b80
  have b59 : ¬ v 59 := u4x2 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b63)
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b126 : ¬ v 126 := u3x0 h.g24.c3290 (neg2 b96) b59
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  exact u11x11 (d12239 v h) (neg2 b102) b198 b162 b126 b197 b161 b125 b123 b159 b195 (neg2 b232)

theorem d12257 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 266 ∨ v 276 ∨ v 273 ∨ v 10 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d12258 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 102 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b124 : v 124 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b59 : v 59 := u3x2 h.g23.c3274 (neg2 b124) (neg2 b94)
  have b35 : v 35 := u3x2 h.g31.c3968 (neg2 b232) (neg2 b82)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  exact u4x4 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58) (neg2 b59)

theorem d12259 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 14 ∨ v 77 ∨ v 80 ∨ ¬ v 6 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  exact u5x5 h.g21.c2995 b60 b77 (neg2 b94) b63 b80

theorem d12262 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 58 ∨ v 27 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b18 : v 18 := u11x9 (d12200 v h) b262 (neg2 b5) b8 (neg2 b7) b382 b354 b326 b298 b27 (neg2 b58)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  exact u2x2 (d8047 v h) (neg2 b122) b2

theorem d12263 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 5 ∨ ¬ v 14 ∨ v 77 ∨ v 80 ∨ v 78 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b55 : ¬ v 55 := u4x3 h.g3.c325 (neg2 b6) (neg2 b14) (neg2 b51)
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d12264 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b102 : v 102 := u4x0 (d12241 v h) b106 b110 (neg2 b73)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b80 : ¬ v 80 := u10x0 (d12255 v h) b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b76 : ¬ v 76 := u7x0 (d12240 v h) (neg2 b75) b78 b19 (neg2 b3) (neg2 b73) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b109 : ¬ v 109 := u8x0 (d12254 v h) (neg2 b20) (neg2 b75) (neg2 b6) b57 (neg2 b3) (neg2 b25) (neg2 b232)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b77 : ¬ v 77 := u5x1 h.g15.c1710 b27 b74 (neg2 b79) b76
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b59 : ¬ v 59 := u8x0 (d12259 v h) (neg2 b7) (neg2 b5) (neg2 b14) b77 b80 (neg2 b6) (neg2 b94)
  have b262 : v 262 := u8x0 (d12262 v h) (neg2 b7) (neg2 b5) b8 (neg2 b20) (neg2 b58) b27 b57
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b35 : v 35 := u5x1 h.g38.c4834 b27 b168 b51 b59
  have b39 : ¬ v 39 := u4x3 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  exact u5x5 h.g16.c2011 b36 b77 b78 b39 b80

theorem d12265 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b102 : v 102 := u4x0 (d12241 v h) b106 b110 (neg2 b73)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b80 : ¬ v 80 := u10x0 (d12255 v h) b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)
  have b20 : ¬ v 20 := u7x0 (d12264 v h) (neg2 b75) (neg2 b6) b57 (neg2 b3) (neg2 b25) (neg2 b232)
  exact u5x5 h.g13.c1466 b20 (neg2 b73) b78 (neg2 b75) b80

theorem d12266 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 8 ∨ v 80 ∨ v 77 ∨ ¬ v 5 ∨ v 78 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : v 13 := u5x3 h.g10.c954 b7 b77 b78 b80
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  exact u5x5 h.g16.c2011 b36 b77 b78 b39 b80

theorem d12267 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 59 ∨ v 63 ∨ ¬ v 13 ∨ v 132 ∨ v 31 ∨ ¬ v 5 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u5x3 h.g37.c4780 b27 b132 b168 b59
  have b55 : v 55 := u5x3 h.g43.c5999 b31 b132 b168 b63
  exact u4x4 h.g1.c157 (neg2 b5) (neg2 b13) (neg2 b51) (neg2 b55)

theorem d12268 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 82 ∨ ¬ v 8 ∨ v 31 ∨ v 20 ∨ v 80 ∨ v 1 ∨ v 75 ∨ v 160 ∨ v 196 ∨ v 159 ∨ v 195 ∨ v 74 ∨ v 78 ∨ v 19 ∨ v 27 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b35 : ¬ v 35 := u7x0 (d12266 v h) (neg2 b8) b80 b77 (neg2 b5) b78 (neg2 b6)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : v 13 := u5x3 h.g10.c954 b7 b77 b78 b80
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b67 : ¬ v 67 := u3x1 h.g22.c3177 (neg2 b111) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b83 : ¬ v 83 := u3x1 h.g22.c3180 (neg2 b111) b36
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b9 : ¬ v 9 := u4x0 h.g1.c108 (neg2 b13) (neg2 b37) (neg2 b39)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b63 : ¬ v 63 := u4x3 h.g8.c696 (neg2 b37) (neg2 b39) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b240 : ¬ v 240 := u5x4 h.g39.c5071 b20 b36 b163 b199
  have b60 : v 60 := u5x4 h.g39.c5072 b20 b36 b163 b199
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : v 235 := u5x4 h.g39.c5070 b20 b36 b163 b199
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b168 : v 168 := u8x0 (d12267 v h) b59 b63 (neg2 b13) b132 b31 (neg2 b5) b27
  have b204 : ¬ v 204 := u11x6 (d10426 v h) b20 b365 b337 b309 b281 (neg2 b168) b368 b340 b284 b312
  have b43 : v 43 := u5x2 h.g37.c4818 b27 (neg2 b127) b204 (neg2 b235)
  have b47 : v 47 := u5x2 h.g43.c6009 b31 b132 b204 b240
  exact u4x4 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43) (neg2 b47)

theorem d12269 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 161 ∨ v 125 ∨ v 197 ∨ ¬ v 102 ∨ v 123 ∨ v 159 ∨ v 195 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  exact u11x11 (d12239 v h) (neg2 b102) b198 b162 b126 b197 b161 b125 b123 b159 b195 (neg2 b232)

theorem d12271 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 13 ∨ ¬ v 8 ∨ v 80 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  exact u5x5 h.g21.c2995 b60 b77 (neg2 b94) b63 b80

theorem d12272 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : ¬ v 75 := u6x0 (d12265 v h) (neg2 b6) b57 (neg2 b3) (neg2 b25) (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b102 : v 102 := u4x0 (d12241 v h) b106 b110 (neg2 b73)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b76 : ¬ v 76 := u10x0 (d12269 v h) b161 b125 b197 (neg2 b102) b123 b159 b195 b19 (neg2 b232)
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b80 : ¬ v 80 := u10x0 (d12255 v h) b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b124 : ¬ v 124 := u3x0 (d12258 v h) (neg2 b102) (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b13 : v 13 := u5x3 h.g10.c954 b7 b77 b78 b80
  have b35 : ¬ v 35 := u7x0 (d12266 v h) (neg2 b8) b80 b77 (neg2 b5) b78 (neg2 b6)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b36 : v 36 := u19x0 (d12268 v h) b82 (neg2 b8) b31 b20 b80 b1 b75 b160 b196 b159 b195 b74 b78 b19 b27 (neg2 b6) b57 (neg2 b94)
  have b37 : v 37 := u5x1 h.g16.c1978 b35 b74 b75 b76
  have b59 : ¬ v 59 := u8x0 (d12271 v h) (neg2 b13) (neg2 b8) b80 b77 (neg2 b5) (neg2 b6) (neg2 b94)
  have b61 : v 61 := u5x1 h.g21.c2962 b59 (neg2 b94) b75 b76
  have b34 : ¬ v 34 := u4x0 h.g8.c682 (neg2 b37) (neg2 b58) (neg2 b61)
  have b60 : ¬ v 60 := u4x2 h.g8.c691 (neg2 b36) (neg2 b37) (neg2 b61)
  have b26 : ¬ v 26 := u4x0 h.g7.c598 (neg2 b29) (neg2 b58) (neg2 b61)
  have b63 : v 63 := u5x3 h.g21.c2995 b60 b77 (neg2 b94) b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b18 : ¬ v 18 := u4x0 h.g5.c488 (neg2 b23) (neg2 b58) (neg2 b63)
  have b2 : ¬ v 2 := u4x0 h.g2.c180 (neg2 b13) (neg2 b58) (neg2 b63)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b276 : v 276 := u6x2 (d12257 v h) b265 b266 b273 b10 b21
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  exact u5x5 h.g35.c4537 b26 b132 (neg2 b158) b204 b240

theorem d12273 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 57 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b236 : ¬ v 236 := u2x0 h.g31.c3988 b93
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b102 : v 102 := u4x0 (d12241 v h) b106 b110 (neg2 b73)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b75 : ¬ v 75 := u6x0 (d12265 v h) (neg2 b6) b57 (neg2 b3) (neg2 b25) (neg2 b232)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b80 : ¬ v 80 := u10x0 (d12255 v h) b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)
  have b76 : ¬ v 76 := u10x0 (d12269 v h) b161 b125 b197 (neg2 b102) b123 b159 b195 b19 (neg2 b232)
  have b20 : v 20 := u6x0 (d12272 v h) (neg2 b6) b57 (neg2 b3) (neg2 b25) (neg2 b232)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b96 : ¬ v 96 := u20x0 (d12256 v h) (neg2 b7) b1 (neg2 b5) (neg2 b14) b77 (neg2 b111) b80 b76 b197 b161 b125 (neg2 b102) b123 b159 b195 b74 (neg2 b6) b57 (neg2 b232)
  have b262 : v 262 := u8x0 (d12262 v h) (neg2 b7) (neg2 b5) b8 (neg2 b20) (neg2 b58) b27 b57
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b35 : v 35 := u5x1 h.g38.c4832 b27 b168 b51 b240
  have b39 : ¬ v 39 := u4x3 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  exact u5x5 h.g16.c2011 b36 b77 b78 b39 b80

theorem d12277 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 120 ∨ v 156 ∨ v 119 ∨ v 155 ∨ v 154 ∨ v 26 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d8055 v h) b261 b262

theorem d12278 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ v 31 ∨ ¬ v 79 ∨ v 265 ∨ v 34 ∨ ¬ v 35 ∨ v 58 ∨ v 27 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 4 ∨ v 26 ∨ v 70 ∨ v 249 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b119 : ¬ v 119 := u3x0 h.g23.c3241 (neg2 b94) b58
  have b191 : ¬ v 191 := u3x0 h.g28.c3705 (neg2 b94) b58
  have b155 : ¬ v 155 := u3x0 h.g25.c3473 (neg2 b94) b58
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 (d10758 v h) (neg2 b101) (neg2 b3)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b341 : ¬ v 341 := u3x0 h.g52.c7094 (neg2 b122) b26
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b96 : ¬ v 96 := u3x1 h.g23.c3257 (neg2 b121) b58
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b29 : v 29 := u5x1 h.g14.c1659 b26 b70 b31 b72
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b216 : ¬ v 216 := u3x1 h.g46.c6518 (neg2 b271) b31
  have b343 : ¬ v 343 := u2x0 h.g52.c7108 b216
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  have b252 : v 252 := u2x1 h.g52.c7116 (neg2 b344)
  have b230 : ¬ v 230 := u3x1 h.g52.c7118 (neg2 b344) b26
  have b250 : v 250 := u4x2 h.g33.c4095 (neg2 b252) b249 b251
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b23 : v 23 := u3x2 h.g32.c4082 (neg2 b250) (neg2 b74)
  have b61 : ¬ v 61 := u4x3 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59)
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  exact u5x5 h.g20.c2887 b58 b61 (neg2 b94) b63 b72

theorem d12279 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 265 ∨ v 34 ∨ v 58 ∨ ¬ v 19 ∨ ¬ v 59 ∨ v 26 ∨ v 6 ∨ v 382 ∨ v 354 ∨ v 326 ∨ v 298 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b204 : v 204 := u5x3 h.g36.c4593 b26 b34 (neg2 b158) b58
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b20 : ¬ v 20 := u4x1 h.g5.c490 (neg2 b19) (neg2 b59) (neg2 b60)
  exact u3x3 h.g45.c6482 (neg2 b267) (neg2 b204) b20

theorem d12280 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b6 : ¬ v 6 := u5x0 (d12273 v h) b57 (neg2 b3) (neg2 b25) (neg2 b232)
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b118 : ¬ v 118 := u3x0 (d10758 v h) (neg2 b101) (neg2 b3)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : ¬ v 34 := u4x1 (d10305 v h) (neg2 b19) b5 (neg2 b18)
  have b155 : ¬ v 155 := u3x0 h.g25.c3473 (neg2 b94) b58
  have b119 : ¬ v 119 := u3x0 h.g23.c3241 (neg2 b94) b58
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b80 : ¬ v 80 := u8x0 (d12277 v h) b120 b156 b119 b155 b154 b26 b118
  have b262 : ¬ v 262 := u12x0 (d12279 v h) b265 b34 b58 (neg2 b19) (neg2 b59) b26 b6 b382 b354 b326 b298
  have b31 : v 31 := u18x1 (d12278 v h) b262 (neg2 b79) b265 b34 (neg2 b35) b58 b27 (neg2 b19) (neg2 b59) (neg2 b74) b4 b26 b70 b249 (neg2 b3) (neg2 b25) (neg2 b94)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b8 : v 8 := u5x0 h.g11.c1198 b77 b78 b14 b80
  have b20 : v 20 := u5x0 h.g13.c1478 (neg2 b73) (neg2 b74) b23 b80
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d12281 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 57 ∨ ¬ v 17 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  exact u4x4 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b57) (neg2 b59)

theorem d12282 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : v 57 := u4x0 (d12280 v h) (neg2 b3) (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u4x0 (d12281 v h) (neg2 b57) (neg2 b17) (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b110 : v 110 := u4x2 (d12241 v h) b102 b106 (neg2 b73)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b6 : v 6 := u3x2 h.g22.c3129 (neg2 b105) (neg2 b69)
  have b27 : v 27 := u3x2 h.g31.c3967 (neg2 b232) (neg2 b78)
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d12283 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b102 : v 102 := u4x0 (d12282 v h) (neg2 b3) (neg2 b25) (neg2 b232)
  have b57 : v 57 := u4x0 (d12280 v h) (neg2 b3) (neg2 b25) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u2x1 h.g56.c7476 (neg2 b105)
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b80 : ¬ v 80 := u8x0 (d12277 v h) b120 b156 b119 b155 b154 b26 b118
  have b76 : ¬ v 76 := u10x0 (d12269 v h) b161 b125 b197 (neg2 b102) b123 b159 b195 b19 (neg2 b232)
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b61 : ¬ v 61 := u4x3 h.g7.c592 (neg2 b25) (neg2 b29) (neg2 b57)
  have b75 : v 75 := u5x3 h.g21.c2953 b59 b61 b74 b76
  have b63 : v 63 := u5x3 h.g21.c2959 b59 b61 b74 b76
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  exact u5x5 h.g11.c1207 b8 b77 (neg2 b70) b14 b80

theorem d12284 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b57 : v 57 := u4x0 (d12280 v h) (neg2 b3) (neg2 b25) (neg2 b232)
  have b106 : ¬ v 106 := u4x0 (d12281 v h) (neg2 b57) (neg2 b17) (neg2 b232)
  have b102 : v 102 := u4x0 (d12282 v h) (neg2 b3) (neg2 b25) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b105 : ¬ v 105 := u4x0 (d12283 v h) (neg2 b3) (neg2 b25) (neg2 b232)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b80 : ¬ v 80 := u10x0 (d12255 v h) b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)
  have b20 : v 20 := u5x0 h.g13.c1463 (neg2 b73) b78 b79 b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b61 : v 61 := u5x1 h.g21.c3043 b60 (neg2 b94) b79 b80
  exact u4x4 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b57) (neg2 b61)

theorem d12285 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 88 ∨ ¬ v 57 ∨ v 113 ∨ ¬ v 75 ∨ ¬ v 58 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b30 : ¬ v 30 := u8x6 (d11869 v h) (neg2 b17) (neg2 b57) b72 b69 (neg2 b58) (neg2 b75) (neg2 b25)
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u9x9 (d12183 v h) (neg2 b57) b46 (neg2 b41) (neg2 b88) b72 b69 (neg2 b58) b30 (neg2 b25)

theorem d12286 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 1 ∨ ¬ v 77 ∨ ¬ v 20 ∨ v 80 ∨ v 79 ∨ ¬ v 75 ∨ v 155 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b61 : v 61 := u5x1 h.g21.c3043 b60 (neg2 b94) b79 b80
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : v 72 := u9x0 (d12285 v h) (neg2 b88) (neg2 b57) b113 (neg2 b75) (neg2 b58) b3 (neg2 b73) (neg2 b25)
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  exact u4x4 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58) (neg2 b61)

theorem d12287 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 4 ∨ ¬ v 157 ∨ v 57 ∨ v 1 ∨ ¬ v 7 ∨ v 80 ∨ v 79 ∨ v 3 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b68 : v 68 := u5x4 h.g20.c2800 b57 b61 (neg2 b94) b67
  have b60 : v 60 := u5x0 h.g21.c3043 b61 (neg2 b94) b79 b80
  have b2 : v 2 := u3x2 h.g25.c3483 (neg2 b157) (neg2 b68)
  exact u4x4 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58) (neg2 b60)

theorem d12288 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 157 ∨ v 18 ∨ v 26 ∨ v 57 ∨ ¬ v 31 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 80 ∨ v 79 ∨ ¬ v 75 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b72 : ¬ v 72 := u10x0 (d12287 v h) (neg2 b4) (neg2 b157) b57 b1 (neg2 b7) b80 b79 b3 (neg2 b94)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b42 : v 42 := u5x0 h.g17.c2193 b69 b46 b47 (neg2 b88)
  have b45 : v 45 := u5x1 h.g19.c2402 b44 b46 b79 b80
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d12289 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 154 ∨ v 26 ∨ v 57 ∨ ¬ v 31 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 80 ∨ v 19 ∨ v 79 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b4 : ¬ v 4 := u15x0 (d12288 v h) (neg2 b157) b18 b26 b57 (neg2 b31) (neg2 b7) (neg2 b20) b80 b79 (neg2 b75) b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b10 : v 10 := u9x6 (d12152 v h) b3 b115 b26 b4 b113 b155 (neg2 b70) b30
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b42 : v 42 := u5x0 h.g17.c2193 b69 b46 b47 (neg2 b88)
  have b45 : v 45 := u5x1 h.g19.c2402 b44 b46 b79 b80
  have b33 : ¬ v 33 := u4x0 h.g7.c617 (neg2 b34) (neg2 b41) (neg2 b42)
  have b37 : ¬ v 37 := u4x1 h.g7.c626 (neg2 b34) (neg2 b42) (neg2 b45)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b9 : v 9 := u9x3 (d11860 v h) b37 b225 b188 (neg2 b10) b185 b3 (neg2 b6) (neg2 b107)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d12290 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 61 ∨ ¬ v 18 ∨ ¬ v 20 ∨ v 80 ∨ v 79 ∨ v 78 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  exact u5x5 h.g17.c2059 b36 b37 b78 b79 b80

theorem d12292 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 19 ∨ v 27 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b80 : ¬ v 80 := u10x0 (d12255 v h) b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b20 : v 20 := u5x0 h.g13.c1463 (neg2 b73) b78 b79 b80
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b57 : ¬ v 57 := u12x0 (d12286 v h) b1 (neg2 b77) (neg2 b20) b80 b79 (neg2 b75) b155 b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b61 : v 61 := u5x1 h.g21.c3043 b60 (neg2 b94) b79 b80
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b34 : ¬ v 34 := u8x0 (d12290 v h) (neg2 b61) (neg2 b18) (neg2 b20) b80 b79 b78 (neg2 b58)
  have b194 : ¬ v 194 := u6x0 (d11051 v h) b274 b2 b34 b1 b153
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b8 : v 8 := u5x0 h.g38.c4955 b122 b44 b194 b60
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b33 : v 33 := u6x4 (d11984 v h) b5 b19 (neg2 b107) b3 (neg2 b232)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b37 : ¬ v 37 := u4x1 h.g7.c620 (neg2 b33) (neg2 b41) (neg2 b45)
  exact u5x5 h.g17.c2059 b36 b37 b78 b79 b80

theorem d12293 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 63 ∨ ¬ v 157 ∨ ¬ v 26 ∨ v 18 ∨ v 57 ∨ v 23 ∨ ¬ v 31 ∨ v 197 ∨ v 195 ∨ v 196 ∨ v 3 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b55 : v 55 := u5x3 h.g43.c5936 b23 b127 b47 b63
  exact u4x4 h.g6.c572 (neg2 b26) (neg2 b31) (neg2 b50) (neg2 b55)

theorem d12294 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 27 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b124 : ¬ v 124 := u3x0 (d12258 v h) (neg2 b102) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b76 : ¬ v 76 := u10x0 (d12269 v h) b161 b125 b197 (neg2 b102) b123 b159 b195 b19 (neg2 b232)
  have b80 : ¬ v 80 := u10x0 (d12255 v h) b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)
  have b20 : v 20 := u5x0 h.g13.c1463 (neg2 b73) b78 b79 b80
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b57 : ¬ v 57 := u12x0 (d12286 v h) b1 (neg2 b77) (neg2 b20) b80 b79 (neg2 b75) b155 b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b18 : ¬ v 18 := u6x0 (d12292 v h) b19 b27 (neg2 b107) (neg2 b25) (neg2 b232)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b26 : v 26 := u13x2 (d12289 v h) b18 b154 b57 (neg2 b31) (neg2 b7) (neg2 b20) b80 b19 b79 (neg2 b107) (neg2 b25) (neg2 b232)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b63 : ¬ v 63 := u4x3 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b127 : v 127 := u13x0 (d12293 v h) b63 (neg2 b157) (neg2 b26) b18 b57 b23 (neg2 b31) b197 b195 b196 b3 (neg2 b25)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b43 : v 43 := u3x2 h.g24.c3288 (neg2 b126) (neg2 b88)
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  exact u5x5 h.g18.c2384 b44 b45 b78 b79 b80

theorem d12295 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 20 ∨ ¬ v 19 ∨ v 79 ∨ v 78 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  exact u5x5 h.g17.c2059 b36 b37 b78 b79 b80

theorem d12296 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 20 ∨ v 27 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b19 : v 19 := u5x0 (d12294 v h) b27 (neg2 b107) (neg2 b25) (neg2 b232)
  have b80 : v 80 := u6x0 (d12295 v h) (neg2 b20) (neg2 b19) b79 b78 (neg2 b6)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b267 : v 267 := u11x1 (d12137 v h) b5 (neg2 b20) b79 b78 (neg2 b17) b3 (neg2 b107) (neg2 b19) (neg2 b6) (neg2 b232)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  exact u4x4 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b49) (neg2 b51)

theorem d12297 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 68 ∨ ¬ v 19 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b33 : v 33 := u7x5 (d8760 v h) b68 b66 b67 b3 (neg2 b6) (neg2 b35)
  exact u4x4 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d12298 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 253 ∨ v 27 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : v 19 := u5x0 (d12294 v h) b27 (neg2 b107) (neg2 b25) (neg2 b232)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b68 : ¬ v 68 := u4x2 (d7899 v h) b79 b78 b7
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b5 : v 5 := u6x0 (d12297 v h) b68 (neg2 b19) (neg2 b107) (neg2 b25) (neg2 b232)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b145 : ¬ v 145 := u3x0 h.g25.c3403 (neg2 b73) b24
  have b217 : ¬ v 217 := u3x0 h.g30.c3867 (neg2 b73) b24
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d12299 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 9 ∨ v 148 ∨ ¬ v 10 ∨ v 168 ∨ v 201 ∨ v 185 ∨ v 16 ∨ v 200 ∨ v 202 ∨ v 253 ∨ v 27 ∨ ¬ v 107 ∨ ¬ v 6 ∨ ¬ v 58 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b379 : ¬ v 379 := u2x0 h.g55.c7407 b148
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b381 : ¬ v 381 := u2x0 h.g55.c7423 b256
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b307 : ¬ v 307 := u3x0 h.g48.c6817 (neg2 b220) b16
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b203 : ¬ v 203 := u2x0 h.g29.c3780 b92
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b35 : v 35 := u5x1 h.g38.c4828 b27 b168 b204 b59
  have b37 : v 37 := u9x0 (d11860 v h) b225 b188 b9 (neg2 b10) b185 b3 (neg2 b6) (neg2 b107)
  exact u4x4 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35) (neg2 b37)

theorem d12300 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 57 ∨ v 27 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b19 : v 19 := u5x0 (d12294 v h) b27 (neg2 b107) (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b7 : v 7 := u6x0 (d12298 v h) b253 b27 (neg2 b107) (neg2 b25) (neg2 b232)
  have b20 : ¬ v 20 := u6x1 (d12296 v h) (neg2 b7) b27 (neg2 b107) (neg2 b25) (neg2 b232)
  have b24 : v 24 := u5x4 h.g13.c1465 b20 (neg2 b73) b78 b79
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b200 : ¬ v 200 := u3x0 h.g29.c3759 (neg2 b73) b20
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b15 : ¬ v 15 := u4x1 h.g0.c46 (neg2 b5) (neg2 b19) (neg2 b24)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b10 : v 10 := u5x1 h.g12.c1248 b8 b78 b79 b16
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b61 : ¬ v 61 := u16x0 (d12299 v h) b9 b148 (neg2 b10) b168 b201 b185 b16 b200 b202 b253 b27 (neg2 b107) (neg2 b6) (neg2 b58) b3
  have b68 : v 68 := u5x4 h.g20.c2800 b57 b61 (neg2 b94) b67
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b35 : v 35 := u5x0 (d11893 v h) (neg2 b68) b1 (neg2 b107) (neg2 b232)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b40 : ¬ v 40 := u4x3 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b35)
  exact u5x5 h.g17.c2064 b36 b37 b78 (neg2 b83) b40

theorem d12301 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 27 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u5x0 (d12294 v h) b27 (neg2 b107) (neg2 b25) (neg2 b232)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b7 : v 7 := u6x0 (d12298 v h) b253 b27 (neg2 b107) (neg2 b25) (neg2 b232)
  have b20 : ¬ v 20 := u6x1 (d12296 v h) (neg2 b7) b27 (neg2 b107) (neg2 b25) (neg2 b232)
  have b24 : v 24 := u5x4 h.g13.c1465 b20 (neg2 b73) b78 b79
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b19) (neg2 b24)
  have b5 : ¬ v 5 := u6x0 (d12300 v h) b57 b27 (neg2 b107) (neg2 b25) (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b10 : v 10 := u5x1 h.g10.c1095 b3 (neg2 b70) b67 b16
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b40 : ¬ v 40 := u4x3 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b35)
  exact u5x5 h.g15.c1818 b33 b37 b66 b67 b40

theorem d12302 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b19 : v 19 := u5x0 (d12294 v h) b27 (neg2 b107) (neg2 b25) (neg2 b232)
  have b57 : v 57 := u5x0 (d12301 v h) b27 (neg2 b107) (neg2 b25) (neg2 b232)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b20 : v 20 := u5x0 h.g13.c1463 (neg2 b73) b78 b79 b80
  exact u6x6 (d12295 v h) b80 (neg2 b20) (neg2 b19) b79 b78 (neg2 b6)

theorem d12303 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 78 ∨ v 79 ∨ ¬ v 75 ∨ v 155 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b20 : v 20 := u5x0 h.g13.c1463 (neg2 b73) b78 b79 b80
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  exact u12x12 (d12286 v h) (neg2 b57) b1 (neg2 b77) (neg2 b20) b80 b79 (neg2 b75) b155 b3 (neg2 b73) (neg2 b25) (neg2 b94)

theorem d12304 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 18 ∨ v 154 ∨ v 80 ∨ ¬ v 20 ∨ v 78 ∨ v 79 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b57 : ¬ v 57 := u9x0 (d12303 v h) b78 b79 (neg2 b75) b155 b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b33 : v 33 := u6x4 (d11984 v h) b5 b19 (neg2 b107) b3 (neg2 b232)
  have b49 : v 49 := u12x4 (d12207 v h) b5 (neg2 b158) b154 b195 b57 b156 b18 b155 (neg2 b107) b197 (neg2 b232)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b37 : v 37 := u5x1 h.g17.c2059 b36 b78 b79 b80
  have b53 : v 53 := u5x1 h.g20.c2709 b52 b78 b79 b80
  exact u4x4 h.g7.c648 (neg2 b33) (neg2 b37) (neg2 b49) (neg2 b53)

theorem d12305 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 31 ∨ v 18 ∨ v 26 ∨ ¬ v 77 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b30 : v 30 := u5x2 h.g14.c1650 b26 (neg2 b77) b31 b72
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d12306 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 26 ∨ ¬ v 7 ∨ ¬ v 77 ∨ v 80 ∨ ¬ v 20 ∨ v 57 ∨ v 79 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b31 : ¬ v 31 := u13x4 (d12289 v h) b18 b154 b26 b57 (neg2 b7) (neg2 b20) b80 b19 b79 (neg2 b107) (neg2 b25) (neg2 b232)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b72 : v 72 := u8x0 (d12305 v h) b31 b18 b26 (neg2 b77) (neg2 b75) (neg2 b73) (neg2 b25)
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  exact u10x10 (d12287 v h) (neg2 b72) (neg2 b4) (neg2 b157) b57 b1 (neg2 b7) b80 b79 b3 (neg2 b94)

theorem d12307 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 80 ∨ ¬ v 20 ∨ v 78 ∨ v 79 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b57 : ¬ v 57 := u9x0 (d12303 v h) b78 b79 (neg2 b75) b155 b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b61 : v 61 := u5x1 h.g21.c3043 b60 (neg2 b94) b79 b80
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b34 : ¬ v 34 := u8x0 (d12290 v h) (neg2 b61) (neg2 b18) (neg2 b20) b80 b79 b78 (neg2 b58)
  have b194 : ¬ v 194 := u6x0 (d11051 v h) b274 b2 b34 b1 b153
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b8 : v 8 := u5x0 h.g38.c4955 b122 b44 b194 b60
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b33 : v 33 := u6x4 (d11984 v h) b5 b19 (neg2 b107) b3 (neg2 b232)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b37 : ¬ v 37 := u4x1 h.g7.c620 (neg2 b33) (neg2 b41) (neg2 b45)
  exact u5x5 h.g17.c2059 b36 b37 b78 b79 b80

theorem d12308 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 20 ∨ v 78 ∨ v 79 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b57 : ¬ v 57 := u9x0 (d12303 v h) b78 b79 (neg2 b75) b155 b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b18 : ¬ v 18 := u8x0 (d12307 v h) b80 (neg2 b20) b78 b79 (neg2 b107) (neg2 b25) (neg2 b232)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b5 : v 5 := u10x0 (d12304 v h) b18 b154 b80 (neg2 b20) b78 b79 (neg2 b107) (neg2 b25) (neg2 b232)
  have b26 : v 26 := u11x1 (d12306 v h) b18 (neg2 b7) (neg2 b77) b80 (neg2 b20) b57 b79 (neg2 b107) (neg2 b25) (neg2 b232)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b41 : v 41 := u6x3 (d10281 v h) b4 b11 b273 b3 b2
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  exact u5x5 h.g38.c4953 b8 b122 b44 b194 b230

theorem d12309 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 80 ∨ ¬ v 20 ∨ v 57 ∨ ¬ v 27 ∨ ¬ v 107 ∨ v 155 ∨ ¬ v 6 ∨ ¬ v 58 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b8 : v 8 := u5x0 h.g38.c4953 b122 b44 b194 b230
  have b12 : v 12 := u5x0 h.g41.c5525 b122 b46 (neg2 b212) b230
  exact u4x4 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d12310 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 157 ∨ ¬ v 75 ∨ v 155 ∨ ¬ v 158 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d12311 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 18 ∨ v 26 ∨ ¬ v 20 ∨ v 78 ∨ v 79 ∨ ¬ v 58 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b190 : v 190 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b2 : v 2 := u2x1 (d7953 v h) (neg2 b190)
  have b77 : ¬ v 77 := u3x1 h.g28.c3694 (neg2 b190) b26
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b64 : v 64 := u5x4 h.g21.c2991 b60 b77 (neg2 b94) b79
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  exact u4x4 h.g2.c181 (neg2 b2) (neg2 b15) (neg2 b58) (neg2 b64)

theorem d12312 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 64 ∨ ¬ v 194 ∨ v 26 ∨ ¬ v 80 ∨ v 28 ∨ v 78 ∨ v 79 ∨ ¬ v 58 ∨ ¬ v 158 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b371 : ¬ v 371 := u3x0 h.g54.c7342 (neg2 b194) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b240 : v 240 := u5x4 h.g36.c4540 b26 b132 (neg2 b158) (neg2 b194)
  have b2 : ¬ v 2 := u4x0 h.g2.c181 (neg2 b15) (neg2 b58) (neg2 b64)
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b369 : v 369 := u5x1 h.g55.c7356 (neg2 b80) b370 b371 b372
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b1 : v 1 := u2x1 (d8059 v h) (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b29 : v 29 := u3x2 h.g54.c7329 (neg2 b369) (neg2 b136)
  exact u4x4 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25) (neg2 b29)

theorem d12313 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 194 ∨ ¬ v 18 ∨ v 26 ∨ ¬ v 80 ∨ ¬ v 20 ∨ v 78 ∨ v 79 ∨ ¬ v 58 ∨ v 153 ∨ ¬ v 158 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b64 : v 64 := u5x4 h.g21.c2991 b60 b77 (neg2 b94) b79
  have b7 : v 7 := u11x0 (d12312 v h) (neg2 b64) (neg2 b194) b26 (neg2 b80) b28 b78 b79 (neg2 b58) (neg2 b158) (neg2 b25)
  have b1 : ¬ v 1 := u4x0 h.g0.c31 (neg2 b7) (neg2 b17) (neg2 b20)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b34 : v 34 := u6x3 (d11051 v h) (neg2 b194) b274 b2 b1 b153
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b40 : ¬ v 40 := u4x1 h.g8.c685 (neg2 b34) (neg2 b58) (neg2 b64)
  exact u5x5 h.g16.c2007 b36 b77 b78 b79 b40

theorem d12314 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 18 ∨ v 26 ∨ ¬ v 80 ∨ ¬ v 20 ∨ v 57 ∨ v 78 ∨ v 79 ∨ ¬ v 27 ∨ ¬ v 107 ∨ v 155 ∨ v 3 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b190 : ¬ v 190 := u8x0 (d12311 v h) (neg2 b18) b26 (neg2 b20) b78 b79 (neg2 b58) (neg2 b94)
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b77 : v 77 := u14x0 (d12313 v h) (neg2 b194) (neg2 b18) b26 (neg2 b80) (neg2 b20) b78 b79 (neg2 b58) b153 (neg2 b158) (neg2 b17) (neg2 b25) (neg2 b94)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b191 : ¬ v 191 := u2x0 h.g28.c3698 b90
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  exact u5x5 h.g28.c3722 (neg2 b194) b190 b191 b192 b193

theorem d12315 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 78 ∨ v 79 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b57 : ¬ v 57 := u9x0 (d12303 v h) b78 b79 (neg2 b75) b155 b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b80 : v 80 := u7x0 (d12308 v h) (neg2 b20) b78 b79 (neg2 b107) (neg2 b25) (neg2 b232)
  have b26 : ¬ v 26 := u12x0 (d12309 v h) (neg2 b80) (neg2 b20) b57 (neg2 b27) (neg2 b107) b155 (neg2 b6) (neg2 b58) b3 (neg2 b73) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b18 : v 18 := u6x0 (d12310 v h) b157 (neg2 b75) b155 (neg2 b158) (neg2 b73)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b194 : ¬ v 194 := u15x0 (d12314 v h) (neg2 b18) b26 (neg2 b80) (neg2 b20) b57 b78 b79 (neg2 b27) (neg2 b107) b155 b3 (neg2 b17) (neg2 b25) (neg2 b94)
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b64 : v 64 := u5x4 h.g21.c2991 b60 b77 (neg2 b94) b79
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  exact u4x4 h.g2.c181 (neg2 b2) (neg2 b15) (neg2 b58) (neg2 b64)

theorem d12316 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ ¬ v 18 ∨ v 26 ∨ ¬ v 24 ∨ v 78 ∨ v 79 ∨ ¬ v 58 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b64 : ¬ v 64 := u4x3 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b58)
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b60 : v 60 := u5x0 h.g21.c2991 b77 (neg2 b94) b79 b64
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  exact u4x4 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58) (neg2 b60)

theorem d12317 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 24 ∨ ¬ v 80 ∨ v 78 ∨ v 79 ∨ ¬ v 27 ∨ ¬ v 107 ∨ v 155 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b57 : ¬ v 57 := u9x0 (d12303 v h) b78 b79 (neg2 b75) b155 b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b18 : v 18 := u6x0 (d12310 v h) b157 (neg2 b75) b155 (neg2 b158) (neg2 b73)
  have b64 : ¬ v 64 := u4x3 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b58)
  have b154 : ¬ v 154 := u8x0 (d12316 v h) (neg2 b18) b26 (neg2 b24) b78 b79 (neg2 b58) (neg2 b94)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b191 : ¬ v 191 := u2x0 h.g28.c3698 b90
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b190 : v 190 := u5x1 h.g28.c3722 (neg2 b194) b191 b192 b193
  have b2 : v 2 := u2x1 (d7953 v h) (neg2 b190)
  have b77 : ¬ v 77 := u3x1 h.g28.c3694 (neg2 b190) b26
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b60 : v 60 := u5x0 h.g21.c2991 b77 (neg2 b94) b79 b64
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  exact u4x4 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58) (neg2 b60)

theorem d12318 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 79 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : ¬ v 57 := u9x0 (d12303 v h) b78 b79 (neg2 b75) b155 b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b20 : ¬ v 20 := u6x0 (d12315 v h) b78 b79 (neg2 b107) (neg2 b25) (neg2 b232)
  have b80 : v 80 := u5x4 h.g13.c1466 b20 (neg2 b73) b78 (neg2 b75)
  have b24 : v 24 := u5x4 h.g13.c1465 b20 (neg2 b73) b78 b79
  have b26 : v 26 := u12x0 (d12317 v h) (neg2 b24) (neg2 b80) b78 b79 (neg2 b27) (neg2 b107) b155 b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b157 : v 157 := u6x1 (d12310 v h) b18 (neg2 b75) b155 (neg2 b158) (neg2 b73)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b16 : v 16 := u5x0 h.g44.c6172 b122 b48 b194 b230
  have b12 : v 12 := u5x0 h.g41.c5525 b122 b46 (neg2 b212) b230
  exact u4x4 h.g2.c223 (neg2 b12) (neg2 b16) (neg2 b22) (neg2 b24)

theorem d12320 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 59 ∨ v 197 ∨ v 161 ∨ v 125 ∨ v 123 ∨ v 159 ∨ v 195 ∨ ¬ v 102 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b126 : ¬ v 126 := u3x0 h.g24.c3290 (neg2 b96) b59
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  exact u11x11 (d12239 v h) (neg2 b102) b198 b162 b126 b197 b161 b125 b123 b159 b195 (neg2 b232)

theorem d12321 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b124 : ¬ v 124 := u3x0 (d12258 v h) (neg2 b102) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x1 (d12310 v h) b18 (neg2 b75) b155 (neg2 b158) (neg2 b73)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b96 : ¬ v 96 := u10x0 (d12320 v h) b59 b197 b161 b125 b123 b159 b195 (neg2 b102) (neg2 b232)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d12322 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 355 ∨ v 299 ∨ v 327 ∨ v 383 ∨ ¬ v 18 ∨ ¬ v 162 ∨ v 225 ∨ v 273 ∨ v 272 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inl z))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b26 : ¬ v 26 := u4x0 (d12321 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : v 79 := u5x1 (d12318 v h) b78 (neg2 b107) (neg2 b25) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b129 : ¬ v 129 := u3x0 h.g24.c3307 (neg2 b94) b60
  have b204 : ¬ v 204 := u10x9 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b131 : v 131 := u5x4 h.g24.c3324 (neg2 b132) b128 b129 b130
  have b84 : v 84 := u2x1 h.g24.c3316 (neg2 b131)
  have b72 : ¬ v 72 := u3x1 h.g24.c3318 (neg2 b131) b8
  have b44 : v 44 := u3x2 h.g24.c3321 (neg2 b131) (neg2 b88)
  have b35 : v 35 := u3x2 h.g26.c3520 (neg2 b162) (neg2 b84)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b41 : ¬ v 41 := u4x2 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b44)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  exact u6x6 (d10281 v h) b4 b11 b273 b41 b3 b2

theorem d12323 (v : Nat → Prop) (h : Inputs v) : v 126 ∨ v 198 ∨ v 59 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b126 : ¬ v 126 := fun z => rejected (Or.inl z)
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b96 : ¬ v 96 := u10x0 (d12320 v h) b59 b197 b161 b125 b123 b159 b195 (neg2 b102) (neg2 b232)
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b26 : ¬ v 26 := u4x0 (d12321 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : v 79 := u5x1 (d12318 v h) b78 (neg2 b107) (neg2 b25) (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b124 : ¬ v 124 := u3x0 (d12258 v h) (neg2 b102) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b162 : v 162 := u11x2 (d12239 v h) (neg2 b102) b198 b126 b197 b161 b125 b123 b159 b195 (neg2 b232)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b20 : ¬ v 20 := u13x0 (d12322 v h) b355 b299 b327 b383 (neg2 b18) (neg2 b162) b225 b273 b272 (neg2 b107) (neg2 b25) (neg2 b232)
  have b80 : v 80 := u5x4 h.g13.c1466 b20 (neg2 b73) b78 (neg2 b75)
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b46 : v 46 := u3x2 h.g30.c3836 (neg2 b211) (neg2 b88)
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d12324 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 194 ∨ v 230 ∨ v 119 ∨ v 118 ∨ ¬ v 41 ∨ ¬ v 79 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 69 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d12325 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 308 ∨ ¬ v 18 ∨ ¬ v 126 ∨ v 267 ∨ v 229 ∨ ¬ v 79 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 107 ∨ v 155 ∨ ¬ v 6 ∨ v 160 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b126 : v 126 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b88 : ¬ v 88 := u3x1 h.g24.c3288 (neg2 b126) b43
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b85 : v 85 := u4x0 h.g17.c2086 b86 b87 b88
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b118 : ¬ v 118 := u3x0 h.g23.c3231 (neg2 b85) b42
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b80 : ¬ v 80 := u12x0 (d12324 v h) b194 b230 b119 b118 (neg2 b41) (neg2 b79) b26 (neg2 b27) (neg2 b6) b69 (neg2 b25)
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b63 : v 63 := u5x3 h.g21.c2995 b60 b77 (neg2 b94) b80
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  exact u4x4 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58) (neg2 b63)

theorem d12326 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 126 ∨ v 267 ∨ v 247 ∨ v 229 ∨ v 246 ∨ ¬ v 79 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 107 ∨ v 155 ∨ ¬ v 6 ∨ v 160 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b126 : v 126 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b41 : ¬ v 41 := u17x0 (d12325 v h) b308 (neg2 b18) (neg2 b126) b267 b229 (neg2 b79) b26 (neg2 b27) (neg2 b107) b155 (neg2 b6) b160 b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b271 : ¬ v 271 := u3x0 h.g45.c6514 (neg2 b194) b26
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b191 : ¬ v 191 := u2x0 h.g28.c3698 b90
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b190 : v 190 := u5x1 h.g28.c3722 (neg2 b194) b191 b192 b193
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  exact u2x2 (d7953 v h) (neg2 b190) b2

theorem d12327 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ v 59 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : ¬ v 198 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b96 : ¬ v 96 := u10x0 (d12320 v h) b59 b197 b161 b125 b123 b159 b195 (neg2 b102) (neg2 b232)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b26 : ¬ v 26 := u4x0 (d12321 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : v 79 := u5x1 (d12318 v h) b78 (neg2 b107) (neg2 b25) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b126 : v 126 := u6x0 (d12323 v h) b198 b59 (neg2 b107) (neg2 b25) (neg2 b232)
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b18 : ¬ v 18 := u17x0 (d12326 v h) (neg2 b126) b267 b247 b229 b246 (neg2 b79) b26 (neg2 b27) (neg2 b107) b155 (neg2 b6) b160 b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x1 (d12310 v h) b18 (neg2 b75) b155 (neg2 b158) (neg2 b73)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b43 : v 43 := u3x2 h.g24.c3288 (neg2 b126) (neg2 b88)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b30 : v 30 := u9x7 (d12156 v h) (neg2 b115) (neg2 b5) b3 b26 b33 (neg2 b107) (neg2 b6) (neg2 b25)
  have b11 : v 11 := u6x1 (d10281 v h) b4 b273 b41 b3 b2
  exact u4x4 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27) (neg2 b30)

theorem d12328 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 157 ∨ ¬ v 198 := by
  apply Classical.byContradiction
  intro rejected
  have b126 : v 126 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b51 : v 51 := u3x2 h.g24.c3289 (neg2 b126) (neg2 b92)
  have b35 : v 35 := u3x2 h.g29.c3752 (neg2 b198) (neg2 b84)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  exact u4x4 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b50) (neg2 b51)

theorem d12329 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 34 ∨ v 41 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : ¬ v 26 := u4x0 (d12321 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : v 79 := u5x1 (d12318 v h) b78 (neg2 b107) (neg2 b25) (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b11 : v 11 := u6x1 (d10281 v h) b4 b273 b41 b3 b2
  exact u4x4 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27) (neg2 b30)

theorem d12330 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 116 ∨ v 59 ∨ ¬ v 27 ∨ ¬ v 107 ∨ v 114 ∨ v 153 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b1 : ¬ v 1 := u6x0 (d11478 v h) b153 (neg2 b27) b59 b35 (neg2 b25)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d12331 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 59 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b198 : v 198 := u5x0 (d12327 v h) b59 (neg2 b107) (neg2 b25) (neg2 b232)
  have b26 : ¬ v 26 := u4x0 (d12321 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : v 79 := u5x1 (d12318 v h) b78 (neg2 b107) (neg2 b25) (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b43 : v 43 := u3x2 h.g29.c3753 (neg2 b198) (neg2 b88)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b35 : v 35 := u8x0 (d12330 v h) b116 b59 (neg2 b27) (neg2 b107) b114 b153 (neg2 b25)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b34 : ¬ v 34 := u6x1 (d12329 v h) (neg2 b35) b41 (neg2 b107) (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b2 : v 2 := u5x4 (d10437 v h) b33 b41 b34 b3
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b30 : v 30 := u9x7 (d12156 v h) (neg2 b115) (neg2 b5) b3 b26 b33 (neg2 b107) (neg2 b6) (neg2 b25)
  have b46 : v 46 := u5x2 h.g17.c2187 b42 b69 b71 (neg2 b88)
  exact u4x4 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43) (neg2 b46)

theorem d12332 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 119 ∨ v 59 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b96 : ¬ v 96 := u10x0 (d12320 v h) b59 b197 b161 b125 b123 b159 b195 (neg2 b102) (neg2 b232)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b198 : v 198 := u5x0 (d12327 v h) b59 (neg2 b107) (neg2 b25) (neg2 b232)
  have b41 : v 41 := u5x0 (d12331 v h) b59 (neg2 b107) (neg2 b25) (neg2 b232)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b88 : ¬ v 88 := u3x1 h.g29.c3753 (neg2 b198) b43
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b18 : v 18 := u6x0 (d12310 v h) b157 (neg2 b75) b155 (neg2 b158) (neg2 b73)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b236 : ¬ v 236 := u2x0 h.g31.c3988 b93
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b86 : ¬ v 86 := u3x1 h.g31.c3969 (neg2 b232) b43
  have b85 : v 85 := u4x0 h.g17.c2086 b86 b87 b88
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b118 : ¬ v 118 := u3x0 h.g23.c3231 (neg2 b85) b42
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b26 : ¬ v 26 := u4x0 (d12321 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : v 79 := u5x1 (d12318 v h) b78 (neg2 b107) (neg2 b25) (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b80 : ¬ v 80 := u12x0 (d12324 v h) b194 b230 b119 b118 (neg2 b41) (neg2 b79) b26 (neg2 b27) (neg2 b6) b69 (neg2 b25)
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b8 : ¬ v 8 := u7x1 (d12266 v h) (neg2 b35) b80 b77 (neg2 b5) b78 (neg2 b6)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b204 : ¬ v 204 := u3x1 h.g48.c6814 (neg2 b307) b8
  have b132 : ¬ v 132 := u5x1 h.g38.c4982 b8 b44 b194 b60
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  exact u5x5 h.g36.c4546 b26 b132 b42 b204 b240

theorem d12333 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 59 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : ¬ v 26 := u4x0 (d12321 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : v 79 := u5x1 (d12318 v h) b78 (neg2 b107) (neg2 b25) (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b198 : v 198 := u5x0 (d12327 v h) b59 (neg2 b107) (neg2 b25) (neg2 b232)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b41 : v 41 := u5x0 (d12331 v h) b59 (neg2 b107) (neg2 b25) (neg2 b232)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b88 : ¬ v 88 := u3x1 h.g29.c3753 (neg2 b198) b43
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b81 : ¬ v 81 := u3x1 h.g25.c3463 (neg2 b154) b34
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b35 : ¬ v 35 := u6x0 (d12332 v h) b119 b59 (neg2 b107) (neg2 b25) (neg2 b232)
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  exact u5x5 (d11883 v h) b35 b84 (neg2 b107) b81 (neg2 b232)

theorem d12334 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b26 : ¬ v 26 := u4x0 (d12321 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : v 79 := u5x1 (d12318 v h) b78 (neg2 b107) (neg2 b25) (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b198 : v 198 := u5x0 (d12327 v h) b59 (neg2 b107) (neg2 b25) (neg2 b232)
  have b41 : v 41 := u5x0 (d12331 v h) b59 (neg2 b107) (neg2 b25) (neg2 b232)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b88 : ¬ v 88 := u3x1 h.g29.c3753 (neg2 b198) b43
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b18 : v 18 := u6x0 (d12310 v h) b157 (neg2 b75) b155 (neg2 b158) (neg2 b73)
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b34 : v 34 := u5x0 (d12333 v h) b59 (neg2 b107) (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  exact u5x5 (d11883 v h) b35 b84 (neg2 b107) b81 (neg2 b232)

theorem d12335 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 83 ∨ v 82 ∨ v 35 ∨ v 76 ∨ v 74 ∨ ¬ v 27 ∨ v 114 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b81 : v 81 := u4x0 h.g15.c1761 b82 b83 b84
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b39 : v 39 := u5x3 h.g16.c1957 b35 (neg2 b81) b74 b76
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  exact u4x4 (d7877 v h) b76 b74 b13 b5

theorem d12336 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b59 : v 59 := u4x0 (d12334 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b26 : ¬ v 26 := u4x0 (d12321 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : v 79 := u5x1 (d12318 v h) b78 (neg2 b107) (neg2 b25) (neg2 b232)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b76 : ¬ v 76 := u10x0 (d12269 v h) b161 b125 b197 (neg2 b102) b123 b159 b195 b19 (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b84 : v 84 := u9x0 (d12335 v h) b83 b82 b35 b76 b74 (neg2 b27) b114 (neg2 b25)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b113 : ¬ v 113 := u5x0 (d11454 v h) b197 b196 b198 b35
  have b126 : v 126 := u11x3 (d12239 v h) (neg2 b102) b198 b162 b197 b161 b125 b123 b159 b195 (neg2 b232)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b18 : v 18 := u5x0 h.g12.c1376 b69 b22 (neg2 b75) b72
  exact u17x17 (d12326 v h) (neg2 b18) (neg2 b126) b267 b247 b229 b246 (neg2 b79) b26 (neg2 b27) (neg2 b107) b155 (neg2 b6) b160 b3 (neg2 b73) (neg2 b25) (neg2 b94)

theorem d12337 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b27 : v 27 := u4x0 (d12302 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u4x0 (d12321 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : v 79 := u5x1 (d12318 v h) b78 (neg2 b107) (neg2 b25) (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b59 : v 59 := u4x0 (d12334 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b35 : v 35 := u4x0 (d12336 v h) (neg2 b107) (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b34 : ¬ v 34 := u4x0 h.g8.c680 (neg2 b35) (neg2 b58) (neg2 b59)
  have b5 : v 5 := u6x0 (d11984 v h) b19 (neg2 b107) b3 b33 (neg2 b232)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b67 : v 67 := u7x2 (d8760 v h) b68 b66 b3 (neg2 b6) b33 (neg2 b35)
  exact u4x4 (d7748 v h) b1 b116 b114 (neg2 b67)

theorem d12338 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 156 ∨ v 67 ∨ v 33 ∨ ¬ v 35 ∨ v 155 ∨ ¬ v 6 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  exact u3x3 h.g25.c3483 (neg2 b157) (neg2 b68) b2

theorem d12339 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 34 ∨ ¬ v 79 ∨ v 26 ∨ ¬ v 83 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  exact u4x4 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d12340 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 187 ∨ v 223 ∨ v 1 ∨ ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d12341 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 72 ∨ v 71 ∨ ¬ v 83 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b34 : v 34 := u5x0 h.g15.c1864 b69 b38 (neg2 b83) b72
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d12342 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 116 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 155 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b72 : ¬ v 72 := u8x0 (d12340 v h) b187 b223 b1 (neg2 b35) (neg2 b5) (neg2 b6) b3
  have b30 : ¬ v 30 := u8x0 (d12341 v h) b72 b71 (neg2 b83) (neg2 b27) (neg2 b35) (neg2 b5) b69
  have b26 : v 26 := u5x0 h.g14.c1617 b69 b30 b71 b72
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b156 : v 156 := u8x1 (d12338 v h) b2 b67 b33 (neg2 b35) b155 (neg2 b6) b3
  exact u3x3 h.g25.c3479 (neg2 b156) (neg2 b83) b34

theorem d12343 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 34 ∨ v 154 ∨ v 74 ∨ v 18 ∨ v 57 ∨ ¬ v 26 ∨ ¬ v 111 ∨ v 77 ∨ v 78 ∨ v 27 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 155 ∨ ¬ v 58 ∨ ¬ v 158 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b67 : ¬ v 67 := u3x1 h.g22.c3177 (neg2 b111) b7
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b68 : v 68 := u5x4 h.g20.c2800 b57 b61 (neg2 b94) b67
  have b13 : v 13 := u5x3 h.g10.c955 b7 b77 b78 (neg2 b68)
  have b2 : v 2 := u3x2 h.g25.c3483 (neg2 b157) (neg2 b68)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  exact u5x5 h.g21.c2968 b59 b61 (neg2 b94) b63 b76

theorem d12344 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 154 ∨ v 18 ∨ v 57 ∨ ¬ v 26 ∨ ¬ v 111 ∨ v 77 ∨ v 78 ∨ v 27 ∨ v 84 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 155 ∨ v 114 ∨ ¬ v 158 ∨ ¬ v 102 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b83 : ¬ v 83 := u17x0 (d12343 v h) b34 b154 b74 b18 b57 (neg2 b26) (neg2 b111) b77 b78 b27 (neg2 b35) (neg2 b5) b155 (neg2 b58) (neg2 b158) (neg2 b94)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b81 : v 81 := u4x0 h.g15.c1761 b82 b83 b84
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  exact u4x4 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33) (neg2 b35)

theorem d12345 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 111 ∨ v 77 ∨ v 78 ∨ v 27 ∨ v 84 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 155 ∨ v 114 ∨ ¬ v 6 ∨ v 124 ∨ ¬ v 102 ∨ ¬ v 262 ∨ ¬ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b34 : v 34 := u17x0 (d12344 v h) b154 b18 b57 (neg2 b26) (neg2 b111) b77 b78 b27 b84 (neg2 b35) (neg2 b5) b155 b114 (neg2 b158) (neg2 b102) (neg2 b94)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b59 : ¬ v 59 := u4x3 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  exact u5x5 h.g37.c4777 b27 b132 b168 (neg2 b199) b59

theorem d12346 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 35 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : ¬ v 8 := u7x1 (d12266 v h) (neg2 b35) b80 b77 (neg2 b5) b78 (neg2 b6)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d12347 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 35 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b124 : ¬ v 124 := u3x0 (d12258 v h) (neg2 b102) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b27 : ¬ v 27 := u8x0 (d12342 v h) b116 (neg2 b35) (neg2 b5) b155 (neg2 b6) b3 (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b26 : ¬ v 26 := u17x0 (d12345 v h) (neg2 b111) b77 b78 b27 b84 (neg2 b35) (neg2 b5) b155 b114 (neg2 b6) b124 (neg2 b102) (neg2 b262) (neg2 b73) (neg2 b25) (neg2 b94)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b80 : v 80 := u6x0 (d12346 v h) b77 (neg2 b5) (neg2 b6) (neg2 b35) b78
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b18 : v 18 := u3x2 h.g25.c3461 (neg2 b154) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  exact u10x10 (d12255 v h) (neg2 b80) b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)

theorem d12348 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 80 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  exact u10x10 (d12255 v h) (neg2 b80) b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)

theorem d12349 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 5 ∨ v 155 ∨ ¬ v 158 ∨ ¬ v 17 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d12350 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 35 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b124 : ¬ v 124 := u3x0 (d12258 v h) (neg2 b102) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b80 : v 80 := u6x0 (d12346 v h) b77 (neg2 b5) (neg2 b6) (neg2 b35) b78
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b19 : v 19 := u5x0 (d12348 v h) (neg2 b80) b27 (neg2 b25) (neg2 b232)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : ¬ v 18 := u9x0 (d12349 v h) (neg2 b19) (neg2 b79) (neg2 b80) (neg2 b5) b155 (neg2 b158) (neg2 b17) (neg2 b25)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b51 : v 51 := u3x2 h.g22.c3133 (neg2 b105) (neg2 b89)
  exact u4x4 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b49) (neg2 b51)

theorem d12351 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 111 ∨ v 110 ∨ v 68 ∨ v 72 ∨ v 188 ∨ v 224 ∨ v 33 ∨ v 1 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 112 ∨ ¬ v 6 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b67 : v 67 := u7x2 (d8760 v h) b68 b66 b3 (neg2 b6) b33 (neg2 b35)
  have b223 : ¬ v 223 := u3x0 h.g30.c3906 (neg2 b67) b1
  have b187 : ¬ v 187 := u3x0 h.g28.c3674 (neg2 b67) b1
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b11 : v 11 := u5x2 h.g9.c807 b2 b69 (neg2 b67) b72
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b26 : v 26 := u5x0 h.g14.c1617 b69 b30 b71 b72
  exact u4x4 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d12352 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 78 ∨ v 68 ∨ v 72 ∨ ¬ v 27 ∨ ¬ v 84 ∨ ¬ v 35 ∨ ¬ v 105 ∨ v 112 ∨ ¬ v 6 ∨ ¬ v 58 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b80 : v 80 := u6x0 (d12346 v h) b77 (neg2 b5) (neg2 b6) (neg2 b35) b78
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b2 : v 2 := u15x0 (d12351 v h) (neg2 b111) b110 b68 b72 b188 b224 b33 b1 (neg2 b27) (neg2 b35) (neg2 b5) b112 (neg2 b6) b3
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4067 (neg2 b84) b38
  have b211 : ¬ v 211 := u3x0 h.g30.c3835 (neg2 b84) b38
  have b71 : v 71 := u5x3 h.g15.c1861 b34 b69 b38 b72
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d12354 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 77 ∨ v 72 ∨ ¬ v 27 ∨ ¬ v 84 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 155 ∨ ¬ v 6 ∨ ¬ v 158 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  exact u4x4 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d12355 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 27 ∨ ¬ v 84 ∨ ¬ v 35 ∨ ¬ v 105 ∨ v 112 ∨ v 155 ∨ ¬ v 6 ∨ ¬ v 58 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b116 : v 116 := u8x1 (d12342 v h) (neg2 b27) (neg2 b35) (neg2 b5) b155 (neg2 b6) b3 (neg2 b25)
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b77 : v 77 := u14x0 (d12352 v h) b78 b68 b72 (neg2 b27) (neg2 b84) (neg2 b35) (neg2 b105) b112 (neg2 b6) (neg2 b58) b3 (neg2 b73) (neg2 b25)
  have b2 : ¬ v 2 := u11x0 (d12354 v h) (neg2 b77) b72 (neg2 b27) (neg2 b84) (neg2 b35) (neg2 b5) b155 (neg2 b6) (neg2 b158) b69
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b67 : v 67 := u7x2 (d8760 v h) b68 b66 b3 (neg2 b6) b33 (neg2 b35)
  have b223 : ¬ v 223 := u3x0 h.g30.c3906 (neg2 b67) b1
  have b187 : ¬ v 187 := u3x0 h.g28.c3674 (neg2 b67) b1
  have b11 : v 11 := u5x2 h.g9.c807 b2 b69 (neg2 b67) b72
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b40 : v 40 := u8x7 (d11901 v h) (neg2 b5) (neg2 b35) b80 b79 b78 (neg2 b6) b12
  exact u8x8 (d11892 v h) (neg2 b35) (neg2 b84) (neg2 b5) b79 b78 b12 (neg2 b6) (neg2 b40)

theorem d12356 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b84 : v 84 := u4x0 (d12347 v h) (neg2 b35) (neg2 b25) (neg2 b232)
  have b27 : v 27 := u4x0 (d12350 v h) (neg2 b35) (neg2 b25) (neg2 b232)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b116 : v 116 := u8x1 (d12342 v h) (neg2 b27) (neg2 b35) (neg2 b5) b155 (neg2 b6) b3 (neg2 b25)
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b78 : v 78 := u12x0 (d12355 v h) (neg2 b27) (neg2 b84) (neg2 b35) (neg2 b105) b112 b155 (neg2 b6) (neg2 b58) b3 (neg2 b73) (neg2 b25)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b67 : v 67 := u7x2 (d8760 v h) b68 b66 b3 (neg2 b6) b33 (neg2 b35)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  exact u3x3 h.g25.c3475 (neg2 b156) (neg2 b67) b2

theorem d12357 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 84 ∨ v 154 ∨ v 2 ∨ v 4 ∨ v 57 ∨ ¬ v 26 ∨ v 1 ∨ v 113 ∨ v 155 ∨ v 3 ∨ ¬ v 17 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x0 (d11051 v h) b274 b2 b34 b1 b153
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  exact u4x4 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41) (neg2 b46)

theorem d12358 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 84 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b35 : ¬ v 35 := u3x0 (d12356 v h) (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b34 : v 34 := u13x0 (d12357 v h) (neg2 b84) b154 b2 b4 b57 (neg2 b26) b1 b113 b155 b3 (neg2 b17) (neg2 b25)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b68 : v 68 := u5x4 h.g20.c2800 b57 b61 (neg2 b94) b67
  have b76 : v 76 := u5x4 h.g21.c2953 b59 b61 b74 b75
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b125 : v 125 := u10x2 (d12269 v h) (neg2 b76) b161 b197 (neg2 b102) b123 b159 b195 b19 (neg2 b232)
  exact u3x3 h.g24.c3280 (neg2 b125) (neg2 b87) b43

theorem d12359 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 84 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b156 : ¬ v 156 := u6x0 (d12358 v h) (neg2 b84) (neg2 b26) (neg2 b27) (neg2 b25) (neg2 b232)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b35 : ¬ v 35 := u3x0 (d12356 v h) (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b34 : v 34 := u13x0 (d12357 v h) (neg2 b84) b154 b2 b4 b57 (neg2 b26) b1 b113 b155 b3 (neg2 b17) (neg2 b25)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b37 : v 37 := u5x1 h.g16.c1981 b35 b74 (neg2 b83) b76
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b67 : v 67 := u5x3 h.g20.c2800 b57 b61 (neg2 b94) b68
  have b75 : v 75 := u5x3 h.g21.c2953 b59 b61 b74 b76
  have b116 : v 116 := u4x1 (d7748 v h) b1 b114 (neg2 b67)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b126 : v 126 := u11x3 (d12239 v h) (neg2 b102) b198 b162 b197 b161 b125 b123 b159 b195 (neg2 b232)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  exact u3x3 h.g24.c3288 (neg2 b126) (neg2 b88) b43

theorem d12360 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b35 : ¬ v 35 := u3x0 (d12356 v h) (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b124 : ¬ v 124 := u3x0 (d12258 v h) (neg2 b102) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b34 : v 34 := u13x0 (d12357 v h) (neg2 b84) b154 b2 b4 b57 (neg2 b26) b1 b113 b155 b3 (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u6x0 (d12358 v h) (neg2 b84) (neg2 b26) (neg2 b27) (neg2 b25) (neg2 b232)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b83 : ¬ v 83 := u6x0 (d12359 v h) (neg2 b84) (neg2 b26) (neg2 b27) (neg2 b25) (neg2 b232)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b75 : ¬ v 75 := u3x1 h.g28.c3742 (neg2 b197) b19
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b61 : v 61 := u5x1 h.g21.c2962 b59 (neg2 b94) b75 b76
  exact u4x4 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58) (neg2 b61)

theorem d12361 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 34 ∨ v 67 ∨ ¬ v 83 ∨ v 2 ∨ v 59 ∨ v 18 ∨ v 57 ∨ v 74 ∨ v 35 ∨ v 155 ∨ ¬ v 58 ∨ ¬ v 158 ∨ ¬ v 73 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b37 : v 37 := u5x1 h.g16.c1981 b35 b74 (neg2 b83) b76
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b68 : v 68 := u5x4 h.g20.c2800 b57 b61 (neg2 b94) b67
  have b75 : v 75 := u5x3 h.g21.c2953 b59 b61 b74 b76
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  exact u6x6 (d12310 v h) b18 b157 (neg2 b75) b155 (neg2 b158) (neg2 b73)

theorem d12362 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u3x0 (d12356 v h) (neg2 b25) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b84 : ¬ v 84 := u5x0 (d12360 v h) (neg2 b26) (neg2 b27) (neg2 b25) (neg2 b232)
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b125 : v 125 := u10x2 (d12269 v h) (neg2 b76) b161 b197 (neg2 b102) b123 b159 b195 b19 (neg2 b232)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b43 : v 43 := u3x2 h.g24.c3280 (neg2 b125) (neg2 b87)
  exact u4x4 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41) (neg2 b43)

theorem d12363 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b35 : ¬ v 35 := u3x0 (d12356 v h) (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b84 : ¬ v 84 := u5x0 (d12360 v h) (neg2 b26) (neg2 b27) (neg2 b25) (neg2 b232)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b76 : ¬ v 76 := u5x0 (d12362 v h) (neg2 b26) (neg2 b27) (neg2 b25) (neg2 b232)
  have b34 : ¬ v 34 := u15x1 (d12361 v h) b76 b67 (neg2 b83) b2 b59 b18 b57 b74 b35 b155 (neg2 b58) (neg2 b158) (neg2 b73) (neg2 b94)
  have b194 : ¬ v 194 := u6x0 (d11051 v h) b274 b2 b34 b1 b153
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b46 : v 46 := u5x2 h.g17.c2187 b42 b69 b71 (neg2 b88)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  exact u4x4 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41) (neg2 b46)

theorem d12364 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 57 ∨ v 156 ∨ v 34 ∨ v 26 ∨ v 1 ∨ ¬ v 27 ∨ v 113 ∨ ¬ v 5 ∨ v 155 ∨ v 3 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  exact u4x4 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27) (neg2 b30)

theorem d12365 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 18 ∨ ¬ v 30 ∨ v 71 ∨ v 72 ∨ v 69 ∨ ¬ v 17 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d12366 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 4 ∨ v 57 ∨ v 34 ∨ v 26 ∨ v 113 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b18 : v 18 := u5x0 h.g12.c1400 (neg2 b73) b22 b71 b72
  have b41 : ¬ v 41 := u8x0 (d12365 v h) (neg2 b18) (neg2 b30) b71 b72 b69 (neg2 b17) (neg2 b25)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d12367 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 27 ∨ ¬ v 105 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b43 : v 43 := u3x2 h.g22.c3132 (neg2 b105) (neg2 b85)
  exact u4x4 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41) (neg2 b43)

theorem d12368 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 157 ∨ v 34 ∨ v 26 ∨ v 113 ∨ ¬ v 58 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b57 : v 57 := u9x2 (d12366 v h) (neg2 b157) b4 b34 b26 b113 b3 (neg2 b73) (neg2 b25)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d12369 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 34 ∨ v 26 ∨ v 74 ∨ ¬ v 27 ∨ v 142 ∨ v 141 ∨ v 113 ∨ ¬ v 105 ∨ v 155 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b141 : ¬ v 141 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b4 : v 4 := u9x0 (d12368 v h) (neg2 b157) b34 b26 b113 (neg2 b58) b3 (neg2 b73) (neg2 b25)
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b57 : v 57 := u12x1 (d12364 v h) b2 b156 b34 b26 b1 (neg2 b27) b113 (neg2 b5) b155 b3 (neg2 b94)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b75 : v 75 := u5x3 h.g21.c2953 b59 b61 b74 b76
  have b63 : v 63 := u5x3 h.g21.c2968 b59 b61 (neg2 b94) b76
  have b14 : ¬ v 14 := u4x1 h.g4.c348 (neg2 b4) (neg2 b58) (neg2 b63)
  have b23 : ¬ v 23 := u4x1 h.g5.c482 (neg2 b17) (neg2 b57) (neg2 b63)
  have b72 : v 72 := u9x0 (d12285 v h) (neg2 b88) (neg2 b57) b113 (neg2 b75) (neg2 b58) b3 (neg2 b73) (neg2 b25)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d12370 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 156 ∨ v 34 ∨ v 1 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 17 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b194 : ¬ v 194 := u6x0 (d11051 v h) b274 b2 b34 b1 b153
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b44 : v 44 := u5x2 h.g38.c4955 b8 b122 b194 b60
  have b41 : ¬ v 41 := u4x2 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b44)
  have b42 : v 42 := u5x0 (d10288 v h) b34 b41 b3 b2
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d12371 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 26 ∨ v 74 ∨ ¬ v 27 ∨ v 142 ∨ v 141 ∨ v 113 ∨ ¬ v 105 ∨ v 112 ∨ v 155 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b141 : ¬ v 141 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b156 : v 156 := u15x0 (d12369 v h) b34 b26 b74 (neg2 b27) b142 b141 b113 (neg2 b105) b155 (neg2 b6) b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b20 : v 20 := u3x2 h.g22.c3163 (neg2 b109) (neg2 b73)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b4 : ¬ v 4 := u11x0 (d12370 v h) b8 (neg2 b20) (neg2 b156) b34 b1 (neg2 b5) (neg2 b6) b3 (neg2 b17) (neg2 b94)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b18 : v 18 := u5x0 h.g12.c1400 (neg2 b73) b22 b71 b72
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d12372 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 18 ∨ v 71 ∨ v 26 ∨ v 69 ∨ ¬ v 17 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d12373 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 200 ∨ v 236 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 7 ∨ v 71 ∨ ¬ v 87 ∨ ¬ v 34 ∨ v 26 ∨ v 1 ∨ ¬ v 27 ∨ v 129 ∨ v 128 ∨ v 113 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 17 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inl z))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b132 : v 132 := u5x1 h.g41.c5341 b29 b168 b204 b240
  exact u5x5 h.g24.c3324 (neg2 b132) b128 b129 b130 b131

theorem d12374 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 200 ∨ v 236 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 87 ∨ v 26 ∨ v 129 ∨ v 128 ∨ v 113 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inl z))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  exact u5x5 h.g35.c4528 b26 b132 b168 b204 b240

theorem d12375 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 4 ∨ ¬ v 34 ∨ v 26 ∨ ¬ v 27 ∨ v 129 ∨ v 128 ∨ v 113 ∨ ¬ v 5 ∨ v 112 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b20 : v 20 := u3x2 h.g22.c3163 (neg2 b109) (neg2 b73)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b200 : ¬ v 200 := u3x0 h.g29.c3760 (neg2 b77) b28
  have b2 : ¬ v 2 := u19x0 (d12373 v h) b200 b236 b8 (neg2 b20) (neg2 b7) b71 (neg2 b87) (neg2 b34) b26 b1 (neg2 b27) b129 b128 b113 (neg2 b6) b3 (neg2 b17) (neg2 b25)
  have b72 : ¬ v 72 := u12x0 (d12374 v h) b200 b236 b8 (neg2 b20) (neg2 b87) b26 b129 b128 b113 b3 (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  exact u4x4 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27) (neg2 b30)

theorem d12376 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 2 ∨ v 72 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  exact u4x4 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27) (neg2 b30)

theorem d12377 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 200 ∨ v 236 ∨ ¬ v 20 ∨ v 8 ∨ ¬ v 88 ∨ v 26 ∨ v 129 ∨ v 128 ∨ v 113 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inl z))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b238 : ¬ v 238 := u3x0 h.g31.c4006 (neg2 b71) b8
  have b202 : ¬ v 202 := u3x0 h.g29.c3774 (neg2 b71) b8
  have b130 : ¬ v 130 := u3x0 h.g24.c3310 (neg2 b71) b8
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  exact u5x5 h.g35.c4528 b26 b132 b168 b204 b240

theorem d12378 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 20 ∨ ¬ v 7 ∨ v 72 ∨ v 26 ∨ ¬ v 27 ∨ ¬ v 5 ∨ v 69 ∨ ¬ v 17 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : v 18 := u7x1 (d12372 v h) b72 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b2 : v 2 := u7x1 (d12376 v h) b71 b72 b26 (neg2 b27) (neg2 b5) b69
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d12379 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 8 ∨ ¬ v 7 ∨ v 72 ∨ v 80 ∨ ¬ v 88 ∨ v 26 ∨ ¬ v 27 ∨ v 129 ∨ v 128 ∨ v 113 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b71 : v 71 := u10x0 (d12378 v h) (neg2 b20) (neg2 b7) b72 b26 (neg2 b27) (neg2 b5) b69 (neg2 b17) (neg2 b25)
  have b77 : v 77 := u5x1 h.g11.c1195 b8 b78 (neg2 b71) b80
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b200 : ¬ v 200 := u3x0 h.g29.c3760 (neg2 b77) b28
  exact u12x12 (d12377 v h) (neg2 b71) b200 b236 (neg2 b20) b8 (neg2 b88) b26 b129 b128 b113 b3 (neg2 b17)

theorem d12380 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 72 ∨ v 80 ∨ ¬ v 88 ∨ v 4 ∨ ¬ v 34 ∨ v 26 ∨ ¬ v 27 ∨ v 129 ∨ v 128 ∨ v 113 ∨ ¬ v 5 ∨ v 112 ∨ ¬ v 6 ∨ ¬ v 58 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : ¬ v 20 := u15x0 (d12379 v h) b8 (neg2 b7) b72 b80 (neg2 b88) b26 (neg2 b27) b129 b128 b113 (neg2 b5) b3 (neg2 b17) (neg2 b25)
  have b109 : ¬ v 109 := u3x0 h.g22.c3163 (neg2 b73) b20
  have b79 : v 79 := u5x3 h.g13.c1463 b20 (neg2 b73) b78 b80
  have b23 : v 23 := u5x3 h.g13.c1469 b20 (neg2 b73) b78 b80
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b18 : v 18 := u7x1 (d12372 v h) b72 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b2 : v 2 := u7x1 (d12376 v h) b71 b72 b26 (neg2 b27) (neg2 b5) b69
  have b41 : ¬ v 41 := u8x0 (d12365 v h) (neg2 b18) (neg2 b30) b71 b72 b69 (neg2 b17) (neg2 b25)
  have b63 : ¬ v 63 := u4x3 h.g5.c488 (neg2 b18) (neg2 b23) (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g4.c404 (neg2 b18) (neg2 b23) (neg2 b34)
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  exact u5x5 h.g42.c5804 b13 b39 b153 b189 b63

theorem d12381 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 34 ∨ v 154 ∨ v 26 ∨ ¬ v 27 ∨ v 129 ∨ v 128 ∨ v 113 ∨ ¬ v 5 ∨ v 112 ∨ v 155 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 73 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b156 : ¬ v 156 := u14x0 (d12375 v h) b4 (neg2 b34) b26 (neg2 b27) b129 b128 b113 (neg2 b5) b112 (neg2 b6) b3 (neg2 b73) (neg2 b25)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b7 : ¬ v 7 := u18x0 (d12380 v h) b72 b80 (neg2 b88) b4 (neg2 b34) b26 (neg2 b27) b129 b128 b113 (neg2 b5) b112 (neg2 b6) (neg2 b58) b3 (neg2 b73) (neg2 b25)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b79 : v 79 := u4x2 (d7898 v h) b80 b78 b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b60 : v 60 := u3x2 h.g50.c6988 (neg2 b328) (neg2 b204)
  have b36 : ¬ v 36 := u4x1 h.g8.c681 (neg2 b34) (neg2 b58) (neg2 b60)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b71 : ¬ v 71 := u5x2 (d11164 v h) (neg2 b225) b334 b3 b12
  have b18 : ¬ v 18 := u8x1 (d12365 v h) (neg2 b41) (neg2 b30) b71 b72 b69 (neg2 b17) (neg2 b25)
  exact u7x7 (d12372 v h) b72 b18 b71 b26 b69 (neg2 b17) (neg2 b25)

theorem d12382 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b35 : ¬ v 35 := u3x0 (d12356 v h) (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b26 : ¬ v 26 := u4x0 (d12363 v h) (neg2 b27) (neg2 b25) (neg2 b232)
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b34 : v 34 := u15x0 (d12371 v h) b26 b74 (neg2 b27) b142 b141 b113 (neg2 b105) b112 b155 (neg2 b6) b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b4 : v 4 := u16x0 (d12381 v h) (neg2 b34) b154 b26 (neg2 b27) b129 b128 b113 (neg2 b5) b112 b155 (neg2 b6) b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b75 : v 75 := u5x3 h.g16.c1979 b35 b37 b74 (neg2 b84)
  have b189 : v 189 := u5x3 h.g39.c5154 b9 b37 b153 b61
  have b53 : v 53 := u5x3 h.g40.c5160 b9 b37 b153 b61
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b51 : ¬ v 51 := u4x2 h.g3.c323 (neg2 b6) (neg2 b10) (neg2 b53)
  have b126 : v 126 := u11x3 (d12239 v h) (neg2 b102) b198 b162 b197 b161 b125 b123 b159 b195 (neg2 b232)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  exact u3x3 h.g24.c3289 (neg2 b126) (neg2 b92) b51

theorem d12383 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b35 : ¬ v 35 := u3x0 (d12356 v h) (neg2 b25) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b26 : ¬ v 26 := u4x0 (d12363 v h) (neg2 b27) (neg2 b25) (neg2 b232)
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b34 : v 34 := u15x0 (d12371 v h) b26 b74 (neg2 b27) b142 b141 b113 (neg2 b105) b112 b155 (neg2 b6) b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b4 : v 4 := u16x0 (d12381 v h) (neg2 b34) b154 b26 (neg2 b27) b129 b128 b113 (neg2 b5) b112 b155 (neg2 b6) b3 (neg2 b73) (neg2 b25) (neg2 b94)
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b71 : ¬ v 71 := u4x0 (d12382 v h) (neg2 b27) (neg2 b25) (neg2 b232)
  have b72 : v 72 := u7x2 (d12376 v h) b71 b2 b26 (neg2 b27) (neg2 b5) b69
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b189 : v 189 := u5x3 h.g39.c5154 b9 b37 b153 b61
  have b53 : v 53 := u5x3 h.g40.c5160 b9 b37 b153 b61
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b76 : v 76 := u5x4 h.g16.c1981 b35 b37 b74 (neg2 b83)
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b51 : ¬ v 51 := u4x2 h.g3.c323 (neg2 b6) (neg2 b10) (neg2 b53)
  have b125 : v 125 := u10x2 (d12269 v h) (neg2 b76) b161 b197 (neg2 b102) b123 b159 b195 b19 (neg2 b232)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  exact u3x3 h.g24.c3281 (neg2 b125) (neg2 b91) b51

theorem d12384 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 80 ∨ v 59 ∨ ¬ v 72 ∨ v 77 ∨ v 78 ∨ v 27 ∨ v 35 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 262 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b14 : v 14 := u5x3 h.g11.c1208 b8 b77 (neg2 b70) (neg2 b72)
  have b51 : v 51 := u5x3 h.g38.c4834 b27 b35 b168 b59
  exact u7x7 (d12263 v h) (neg2 b51) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)

theorem d12385 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 72 ∨ v 26 ∨ ¬ v 111 ∨ v 78 ∨ v 27 ∨ v 119 ∨ v 35 ∨ ¬ v 105 ∨ v 155 ∨ ¬ v 6 ∨ ¬ v 58 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b80 : ¬ v 80 := u8x0 (d12277 v h) b120 b156 b119 b155 b154 b26 b118
  have b8 : v 8 := u12x0 (d12384 v h) b80 b59 (neg2 b72) b77 b78 b27 b35 (neg2 b5) (neg2 b6) (neg2 b70) (neg2 b262)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b60 : ¬ v 60 := u4x3 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b58)
  have b34 : ¬ v 34 := u4x2 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b36)
  have b67 : ¬ v 67 := u4x3 (d7901 v h) b80 b78 b7
  have b95 : ¬ v 95 := u3x1 h.g22.c3183 (neg2 b111) b60
  have b10 : v 10 := u5x1 h.g10.c1094 b3 (neg2 b70) b67 (neg2 b72)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b53 : v 53 := u5x3 h.g40.c5160 b9 b37 b153 b61
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  exact u4x4 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50) (neg2 b53)

theorem d12386 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 26 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b27 : ¬ v 27 := u3x0 (d12383 v h) (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b35 : ¬ v 35 := u3x0 (d12356 v h) (neg2 b25) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b4 : ¬ v 4 := u13x0 (d12385 v h) (neg2 b72) b26 (neg2 b111) b78 b27 b119 b35 (neg2 b105) b155 (neg2 b6) (neg2 b58) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b18 : v 18 := u3x2 h.g25.c3461 (neg2 b154) (neg2 b73)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b10 : v 10 := u5x1 (d11874 v h) (neg2 b72) b1 b3 (neg2 b70)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b80 : ¬ v 80 := u5x1 (d12348 v h) b19 b27 (neg2 b25) (neg2 b232)
  have b76 : ¬ v 76 := u10x0 (d12269 v h) b161 b125 b197 (neg2 b102) b123 b159 b195 b19 (neg2 b232)
  have b8 : v 8 := u12x0 (d12384 v h) b80 b59 (neg2 b72) b77 b78 b27 b35 (neg2 b5) (neg2 b6) (neg2 b70) (neg2 b262)
  have b37 : v 37 := u5x1 h.g16.c1981 b35 b74 (neg2 b83) b76
  exact u4x4 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36) (neg2 b37)

theorem d12387 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 26 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b27 : ¬ v 27 := u3x0 (d12383 v h) (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b72 : ¬ v 72 := u4x0 (d12386 v h) b26 (neg2 b25) (neg2 b232)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b18 : v 18 := u3x2 h.g25.c3461 (neg2 b154) (neg2 b73)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b43 : v 43 := u3x2 h.g22.c3132 (neg2 b105) (neg2 b85)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b71 : v 71 := u8x3 (d12365 v h) (neg2 b41) (neg2 b18) (neg2 b30) b72 b69 (neg2 b17) (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b80 : ¬ v 80 := u5x1 (d12348 v h) b19 b27 (neg2 b25) (neg2 b232)
  have b8 : v 8 := u3x2 h.g22.c3178 (neg2 b111) (neg2 b71)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : ¬ v 13 := u4x1 h.g1.c129 (neg2 b5) (neg2 b43) (neg2 b47)
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d12388 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 34 ∨ v 80 ∨ v 77 ∨ v 78 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  exact u4x4 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b58) (neg2 b60)

theorem d12389 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 10 ∨ v 68 ∨ v 66 ∨ v 67 ∨ ¬ v 8 ∨ ¬ v 34 ∨ v 80 ∨ ¬ v 157 ∨ ¬ v 30 ∨ v 77 ∨ v 35 ∨ ¬ v 58 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b60 : ¬ v 60 := u4x3 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b58)
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  have b63 : v 63 := u5x3 h.g21.c2995 b60 b77 (neg2 b94) b80
  have b33 : v 33 := u5x0 h.g15.c1816 b37 b66 b67 b68
  have b39 : ¬ v 39 := u4x1 h.g8.c684 (neg2 b34) (neg2 b58) (neg2 b63)
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  exact u5x5 h.g16.c2002 b35 b37 b38 b39 b76

theorem d12390 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 34 ∨ v 80 ∨ ¬ v 157 ∨ ¬ v 30 ∨ v 77 ∨ v 78 ∨ v 35 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b67 : ¬ v 67 := u4x3 (d7901 v h) b80 b78 b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b59 : ¬ v 59 := u8x0 (d12271 v h) (neg2 b13) (neg2 b8) b80 b77 (neg2 b5) (neg2 b6) (neg2 b94)
  have b2 : ¬ v 2 := u7x0 (d12388 v h) (neg2 b13) (neg2 b34) b80 b77 b78 (neg2 b58)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b36 : ¬ v 36 := u16x0 (d12389 v h) (neg2 b10) b68 b66 b67 (neg2 b8) (neg2 b34) b80 (neg2 b157) (neg2 b30) b77 b35 (neg2 b58) (neg2 b17) (neg2 b25) (neg2 b94)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b63 : ¬ v 63 := u4x3 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58)
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b61 : ¬ v 61 := u4x3 h.g4.c355 (neg2 b8) (neg2 b10) (neg2 b60)
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  have b76 : v 76 := u5x4 h.g21.c2968 b59 b61 (neg2 b94) b63
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  exact u3x3 h.g26.c3485 (neg2 b157) (neg2 b76) b18

theorem d12391 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 80 ∨ v 77 ∨ v 78 ∨ v 27 ∨ v 35 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 262 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b59 : v 59 := u5x4 h.g38.c4834 b27 b35 b168 b51
  exact u8x8 (d12259 v h) (neg2 b59) (neg2 b7) (neg2 b5) (neg2 b14) b77 b80 (neg2 b6) (neg2 b94)

theorem d12392 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b27 : ¬ v 27 := u3x0 (d12383 v h) (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b35 : ¬ v 35 := u3x0 (d12356 v h) (neg2 b25) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b72 : ¬ v 72 := u4x0 (d12386 v h) b26 (neg2 b25) (neg2 b232)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b154 : ¬ v 154 := u4x0 (d12387 v h) b26 (neg2 b25) (neg2 b232)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b80 : ¬ v 80 := u8x0 (d12277 v h) b120 b156 b119 b155 b154 b26 b118
  have b8 : v 8 := u10x0 (d12391 v h) b80 b77 b78 b27 b35 (neg2 b5) (neg2 b6) (neg2 b262) (neg2 b94)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b34 : ¬ v 34 := u14x1 (d12390 v h) (neg2 b8) b80 (neg2 b157) (neg2 b30) b77 b78 b35 (neg2 b5) (neg2 b6) b3 (neg2 b17) (neg2 b25) (neg2 b94)
  have b67 : ¬ v 67 := u4x3 (d7901 v h) b80 b78 b7
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b4 : v 4 := u9x0 (d12368 v h) (neg2 b157) b34 b26 b113 (neg2 b58) b3 (neg2 b73) (neg2 b25)
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b33 : ¬ v 33 := u4x2 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b38)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  exact u4x4 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36) (neg2 b37)

theorem d12393 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 59 ∨ ¬ v 13 ∨ v 67 ∨ v 74 ∨ v 18 ∨ v 57 ∨ ¬ v 26 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 58 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b68 : v 68 := u5x4 h.g20.c2800 b57 b61 (neg2 b94) b67
  have b63 : v 63 := u5x3 h.g21.c2968 b59 b61 (neg2 b94) b76
  have b2 : v 2 := u3x2 h.g25.c3483 (neg2 b157) (neg2 b68)
  exact u4x4 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58) (neg2 b63)

theorem d12394 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 154 ∨ v 74 ∨ v 18 ∨ v 57 ∨ ¬ v 26 ∨ ¬ v 111 ∨ v 77 ∨ v 78 ∨ v 27 ∨ v 35 ∨ ¬ v 5 ∨ v 155 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 262 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u10x0 (d12391 v h) b80 b77 b78 b27 b35 (neg2 b5) (neg2 b6) (neg2 b262) (neg2 b94)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b67 : ¬ v 67 := u4x3 (d7901 v h) b80 b78 b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b59 : ¬ v 59 := u8x0 (d12271 v h) (neg2 b13) (neg2 b8) b80 b77 (neg2 b5) (neg2 b6) (neg2 b94)
  have b157 : ¬ v 157 := u12x0 (d12393 v h) b59 (neg2 b13) b67 b74 b18 b57 (neg2 b26) (neg2 b79) b27 (neg2 b58) (neg2 b94)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b44 : v 44 := u3x2 h.g22.c3181 (neg2 b111) (neg2 b87)
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b51 : v 51 := u5x3 h.g38.c4852 b27 b35 b43 b59
  have b55 : ¬ v 55 := u4x3 h.g1.c157 (neg2 b5) (neg2 b13) (neg2 b51)
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d12395 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b73 : v 73 := u3x0 (d12238 v h) (neg2 b25) (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b3 : ¬ v 3 := u3x0 (d12284 v h) (neg2 b25) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b124 : ¬ v 124 := u3x0 (d12258 v h) (neg2 b102) (neg2 b232)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b107 : ¬ v 107 := u3x0 (d12337 v h) (neg2 b25) (neg2 b232)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b35 : ¬ v 35 := u3x0 (d12356 v h) (neg2 b25) (neg2 b232)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b27 : ¬ v 27 := u3x0 (d12383 v h) (neg2 b25) (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b26 : v 26 := u3x0 (d12392 v h) (neg2 b25) (neg2 b232)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b80 : v 80 := u17x0 (d12394 v h) b154 b74 b18 b57 (neg2 b26) (neg2 b111) b77 b78 b27 b35 (neg2 b5) b155 (neg2 b6) (neg2 b58) (neg2 b262) (neg2 b94)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b19 : v 19 := u5x0 (d12348 v h) (neg2 b80) b27 (neg2 b25) (neg2 b232)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b51 : v 51 := u3x2 h.g22.c3133 (neg2 b105) (neg2 b89)
  exact u4x4 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b49) (neg2 b51)

theorem d12396 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ v 197 ∨ v 196 ∨ v 198 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : ¬ v 33 := u5x1 (d12229 v h) (neg2 b113) b198 b196 b197
  exact u2x2 (d7928 v h) (neg2 b81) b33

theorem d12397 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 102 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 80 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b113 : ¬ v 113 := u4x0 (d12396 v h) b197 b196 b198
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b3 : v 3 := u3x2 h.g23.c3203 (neg2 b114) (neg2 b70)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  exact u10x10 (d12255 v h) (neg2 b80) b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)

theorem d12413 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 73 ∨ v 197 ∨ ¬ v 75 ∨ ¬ v 102 ∨ ¬ v 80 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  exact u10x10 (d12255 v h) (neg2 b80) b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)

theorem d12417 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 107 ∨ ¬ v 70 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 17 ∨ v 116 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b19 : v 19 := u3x2 h.g28.c3742 (neg2 b197) (neg2 b75)
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b49 : ¬ v 49 := u4x2 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b51)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b115 : ¬ v 115 := u3x0 h.g23.c3215 (neg2 b91) b49
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d12420 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ ¬ v 17 ∨ v 116 ∨ v 110 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u4x2 (d9175 v h) b102 b110 b109
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b57 : ¬ v 57 := u4x1 (d12281 v h) (neg2 b106) (neg2 b17) (neg2 b232)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b114 : ¬ v 114 := u3x0 h.g23.c3208 (neg2 b94) b57
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  exact u3x3 h.g23.c3213 (neg2 b115) (neg2 b79) b25

theorem d12424 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 75 ∨ v 195 ∨ v 159 ∨ v 123 ∨ ¬ v 102 ∨ ¬ v 80 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  exact u10x10 (d12255 v h) (neg2 b80) b197 b161 b125 (neg2 b102) b123 b159 b195 b27 (neg2 b232)

theorem d12429 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 19 ∨ v 5 ∨ v 79 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 78 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b20 : ¬ v 20 := u4x2 (d9352 v h) (neg2 b19) (neg2 b36) b5
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b24 : v 24 := u5x4 h.g13.c1441 b20 b77 b78 (neg2 b75)
  have b16 : v 16 := u5x4 h.g11.c1194 b8 b77 b78 b79
  exact u4x4 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b19) (neg2 b24)

theorem d12431 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 19 ∨ v 79 ∨ ¬ v 6 ∨ ¬ v 70 ∨ v 78 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b24 : ¬ v 24 := u4x1 h.g4.c410 (neg2 b19) (neg2 b35) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b20 : v 20 := u5x0 h.g13.c1438 b77 b78 b79 b24
  have b8 : v 8 := u5x0 h.g11.c1203 b77 (neg2 b70) b79 b16
  exact u4x4 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19) (neg2 b20)

theorem d12432 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 19 ∨ ¬ v 5 ∨ v 79 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 78 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19)
  have b16 : v 16 := u5x4 h.g11.c1194 b8 b77 b78 b79
  have b24 : v 24 := u5x4 h.g13.c1441 b20 b77 b78 (neg2 b75)
  exact u4x4 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b19) (neg2 b24)

theorem d12434 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 5 ∨ v 79 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 70 ∨ v 78 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u8x0 (d12432 v h) (neg2 b19) (neg2 b5) b79 (neg2 b75) (neg2 b6) b78 b77
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b24 : ¬ v 24 := u4x3 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b20 : v 20 := u5x0 h.g13.c1438 b77 b78 b79 b24
  have b8 : v 8 := u5x0 h.g11.c1203 b77 (neg2 b70) b79 b16
  exact u4x4 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19) (neg2 b20)

theorem d12439 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 102 ∨ v 80 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u10x0 (d12391 v h) b80 b77 b78 b27 b35 (neg2 b5) (neg2 b6) (neg2 b262) (neg2 b94)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b20 : ¬ v 20 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b23 : v 23 := u5x3 h.g13.c1469 b20 (neg2 b73) b78 b80
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d12442 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 19 ∨ ¬ v 59 ∨ v 80 ∨ v 78 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b20 : ¬ v 20 := u4x3 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19)
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b63 : v 63 := u5x3 h.g21.c2995 b60 b77 (neg2 b94) b80
  exact u4x4 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59) (neg2 b63)

theorem d12443 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 80 ∨ v 78 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b7 : ¬ v 7 := u7x0 (d12442 v h) (neg2 b5) (neg2 b19) (neg2 b59) b80 b78 (neg2 b232)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b23 : ¬ v 23 := u4x3 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b20 : v 20 := u5x0 h.g13.c1451 b77 (neg2 b74) b23 b80
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  exact u4x4 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59) (neg2 b60)

theorem d12444 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 33 ∨ v 68 ∨ ¬ v 84 ∨ v 57 ∨ ¬ v 35 ∨ v 66 ∨ ¬ v 59 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  exact u4x4 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59) (neg2 b61)

theorem d12446 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 5 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 80 ∨ v 78 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b39 : ¬ v 39 := u4x1 h.g8.c689 (neg2 b35) (neg2 b59) (neg2 b63)
  have b23 : ¬ v 23 := u4x1 h.g5.c493 (neg2 b19) (neg2 b59) (neg2 b63)
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  have b20 : v 20 := u5x0 h.g13.c1451 b77 (neg2 b74) b23 b80
  exact u4x4 (d9352 v h) (neg2 b19) (neg2 b36) (neg2 b20) b5

theorem d12454 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 35 ∨ v 79 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 5 ∨ v 78 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b40 : ¬ v 40 := u4x3 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b35)
  have b8 : v 8 := u5x0 h.g11.c1203 b77 (neg2 b70) b79 b16
  have b36 : v 36 := u5x0 h.g16.c2007 b77 b78 b79 b40
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d12455 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 79 ∨ v 77 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 5 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : ¬ v 15 := u8x0 (d12454 v h) (neg2 b35) b79 (neg2 b6) (neg2 b70) (neg2 b5) b78 b77
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b16 : v 16 := u5x4 h.g11.c1194 b8 b77 b78 b79
  have b40 : v 40 := u5x4 h.g16.c2007 b36 b77 b78 b79
  exact u4x4 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35) (neg2 b40)

theorem d12456 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 80 ∨ v 19 ∨ ¬ v 5 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b113 : ¬ v 113 := u4x0 (d12396 v h) b197 b196 b198
  have b73 : ¬ v 73 := u8x1 (d12413 v h) b19 b197 (neg2 b75) (neg2 b102) (neg2 b80) b27 (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b79 : ¬ v 79 := u5x3 h.g14.c1684 b27 b73 b74 (neg2 b80)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b35 : ¬ v 35 := u7x0 (d12455 v h) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5) b78
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d12457 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 19 ∨ ¬ v 5 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b75 : ¬ v 75 := u6x0 (d12456 v h) (neg2 b80) b19 (neg2 b5) b27 (neg2 b232)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u5x1 h.g14.c1681 b27 b74 b75 (neg2 b80)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : ¬ v 79 := u7x0 (d12397 v h) (neg2 b102) (neg2 b6) (neg2 b17) (neg2 b80) b27 (neg2 b232)
  exact u2x2 h.g22.c3176 (neg2 b111) b79

theorem d12458 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 19 ∨ ¬ v 5 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b80 : ¬ v 80 := u5x0 (d12457 v h) b19 (neg2 b5) b27 (neg2 b232)
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b59 : ¬ v 59 := u8x0 (d12259 v h) (neg2 b7) (neg2 b5) (neg2 b14) b77 b80 (neg2 b6) (neg2 b94)
  have b43 : v 43 := u5x2 h.g38.c4852 b27 b35 b51 b59
  have b47 : ¬ v 47 := u4x3 h.g3.c297 (neg2 b6) (neg2 b14) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  exact u5x5 h.g18.c2336 b44 b77 b78 b47 b80

theorem d12459 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 8 ∨ ¬ v 13 ∨ v 80 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 78 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b55 : ¬ v 55 := u4x3 h.g1.c157 (neg2 b5) (neg2 b13) (neg2 b51)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d12460 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 5 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b80 : ¬ v 80 := u5x0 (d12457 v h) b19 (neg2 b5) b27 (neg2 b232)
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b7 : ¬ v 7 := u5x0 (d12458 v h) b19 (neg2 b5) b27 (neg2 b232)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b59 : ¬ v 59 := u8x0 (d12271 v h) (neg2 b13) (neg2 b8) b80 b77 (neg2 b5) (neg2 b6) (neg2 b94)
  have b51 : ¬ v 51 := u8x0 (d12459 v h) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77
  have b43 : v 43 := u5x2 h.g38.c4852 b27 b35 b51 b59
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  exact u5x5 h.g18.c2336 b44 b77 b78 b47 b80

theorem d12461 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 5 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b19 : v 19 := u4x0 (d12460 v h) (neg2 b5) b27 (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b102 : ¬ v 102 := u5x1 (d12439 v h) (neg2 b19) b80 b27 (neg2 b232)
  have b106 : v 106 := u4x2 (d9175 v h) b102 b110 b109
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  exact u6x6 (d12443 v h) (neg2 b5) (neg2 b59) (neg2 b74) b80 b78 (neg2 b232)

theorem d12462 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 116 ∨ v 110 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u4x2 (d9175 v h) b102 b110 b109
  have b17 : ¬ v 17 := u5x1 (d12420 v h) b102 b116 b110 (neg2 b232)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  exact u3x3 h.g23.c3213 (neg2 b115) (neg2 b79) b25

theorem d12463 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 19 ∨ ¬ v 5 ∨ v 78 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b75 : ¬ v 75 := u8x3 (d12434 v h) (neg2 b19) (neg2 b5) b79 (neg2 b6) (neg2 b70) b78 b77
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  exact u2x2 (d7536 v h) (neg2 b112) b107

theorem d12464 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 5 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b80 : v 80 := u4x0 (d12461 v h) (neg2 b5) b27 (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b102 : v 102 := u4x0 (d12462 v h) b116 b110 (neg2 b232)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b19 : v 19 := u4x0 (d12460 v h) (neg2 b5) b27 (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u7x0 (d12463 v h) (neg2 b6) (neg2 b70) (neg2 b19) (neg2 b5) b78 b77
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b17 : ¬ v 17 := u7x3 (d12397 v h) (neg2 b79) (neg2 b102) (neg2 b6) (neg2 b80) b27 (neg2 b232)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  exact u2x2 h.g22.c3127 (neg2 b105) b73

theorem d12465 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b80 : v 80 := u4x0 (d12461 v h) (neg2 b5) b27 (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b102 : v 102 := u4x0 (d12462 v h) b116 b110 (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : ¬ v 6 := u4x0 (d12464 v h) (neg2 b5) b27 (neg2 b232)
  exact u3x3 h.g31.c3965 (neg2 b232) (neg2 b70) b6

theorem d12466 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : ¬ v 5 := u3x0 (d12465 v h) b27 (neg2 b232)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b80 : v 80 := u4x3 h.g13.c1517 b77 b78 b79
  have b19 : v 19 := u9x0 (d12424 v h) (neg2 b75) b195 b159 b123 (neg2 b102) (neg2 b80) b27 (neg2 b232)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b36 : ¬ v 36 := u8x0 (d12429 v h) (neg2 b19) b5 b79 (neg2 b75) (neg2 b6) b78 b77
  have b40 : ¬ v 40 := u8x1 (d12431 v h) (neg2 b35) (neg2 b19) b79 (neg2 b6) (neg2 b70) b78 b77
  exact u5x5 h.g16.c2007 b36 b77 b78 b79 b40

theorem d12467 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 5 ∨ v 77 ∨ ¬ v 19 ∨ ¬ v 59 ∨ v 80 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : ¬ v 63 := u8x0 (d12446 v h) b5 (neg2 b19) (neg2 b59) (neg2 b74) b80 b78 b77
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b36 : ¬ v 36 := u4x1 h.g8.c686 (neg2 b35) (neg2 b59) (neg2 b60)
  have b20 : ¬ v 20 := u4x1 h.g5.c490 (neg2 b19) (neg2 b59) (neg2 b60)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  exact u4x4 h.g4.c409 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d12468 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g31.c3967 (neg2 b232) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b5 : ¬ v 5 := u3x0 (d12465 v h) b27 (neg2 b232)
  have b102 : ¬ v 102 := u3x0 (d12466 v h) b27 (neg2 b232)
  have b106 : v 106 := u4x2 (d9175 v h) b102 b110 b109
  have b116 : v 116 := u4x1 (d12462 v h) b102 b110 (neg2 b232)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  exact u7x7 (d12467 v h) (neg2 b74) b5 b77 (neg2 b19) (neg2 b59) b80 b78

theorem d12469 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 19 ∨ v 78 ∨ v 80 ∨ v 5 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : ¬ v 59 := u7x4 (d12467 v h) (neg2 b74) b5 b77 (neg2 b19) b80 b78
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  exact u4x4 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35) (neg2 b39)

theorem d12470 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 78 ∨ v 80 ∨ v 5 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b74 : ¬ v 74 := u6x0 (d12469 v h) (neg2 b19) b78 b80 b5 (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  exact u4x4 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35) (neg2 b39)

theorem d12471 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 8 ∨ ¬ v 6 ∨ ¬ v 107 ∨ v 78 ∨ v 80 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  exact u4x4 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43) (neg2 b44)

theorem d12472 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 8 ∨ ¬ v 39 ∨ ¬ v 35 ∨ ¬ v 6 ∨ v 78 ∨ v 80 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b47 : ¬ v 47 := u4x3 h.g7.c633 (neg2 b35) (neg2 b39) (neg2 b43)
  exact u5x5 h.g18.c2336 b44 b77 b78 b47 b80

theorem d12478 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 3 ∨ v 73 ∨ ¬ v 14 ∨ v 76 ∨ ¬ v 6 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  exact u5x5 h.g21.c2905 b59 b73 b74 b63 b76

theorem d12480 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 3 ∨ v 67 ∨ ¬ v 70 ∨ v 78 ∨ v 80 ∨ v 66 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  exact u4x4 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d12481 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 197 ∨ v 161 ∨ v 125 ∨ ¬ v 102 ∨ v 5 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b126 : ¬ v 126 := u3x0 h.g24.c3284 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  exact u11x11 (d12239 v h) (neg2 b102) b198 b162 b126 b197 b161 b125 b123 b159 b195 (neg2 b232)

theorem d12482 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 68 ∨ ¬ v 6 ∨ v 67 ∨ v 66 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d12483 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 35 ∨ v 197 ∨ v 161 ∨ v 160 ∨ v 196 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d12484 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 80 ∨ v 5 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b19 : ¬ v 19 := u5x0 (d12470 v h) b78 b80 b5 (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b76 : ¬ v 76 := u10x0 (d12269 v h) b161 b125 b197 (neg2 b102) b123 b159 b195 b19 (neg2 b232)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b68 : ¬ v 68 := u7x0 (d12481 v h) b197 b161 b125 (neg2 b102) b5 (neg2 b232)
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b3 : v 3 := u8x1 (d12480 v h) b68 b67 (neg2 b70) b78 b80 b66 (neg2 b232)
  have b35 : ¬ v 35 := u8x0 (d12482 v h) (neg2 b3) (neg2 b29) b68 (neg2 b6) b67 b66 (neg2 b27)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b81 : v 81 := u5x3 (d11883 v h) b35 b84 (neg2 b107) (neg2 b232)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b39 : v 39 := u5x3 h.g16.c1957 b35 (neg2 b81) b74 b76
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  exact u4x4 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33) (neg2 b39)

theorem d12485 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 3 ∨ ¬ v 102 ∨ ¬ v 78 ∨ v 5 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b35 : ¬ v 35 := u8x0 (d12482 v h) (neg2 b3) (neg2 b29) b68 (neg2 b6) b67 b66 (neg2 b27)
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b76 : ¬ v 76 := u10x0 (d12269 v h) b161 b125 b197 (neg2 b102) b123 b159 b195 b19 (neg2 b232)
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b63 : v 63 := u5x3 h.g21.c2968 b59 b61 (neg2 b94) b76
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b1 : ¬ v 1 := u4x0 h.g2.c174 (neg2 b13) (neg2 b57) (neg2 b63)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  exact u2x2 (d7937 v h) (neg2 b113) b1

theorem d12486 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 68 ∨ ¬ v 3 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 160 ∨ v 114 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  exact u3x3 h.g26.c3510 (neg2 b161) (neg2 b75) b19

theorem d12487 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 102 ∨ ¬ v 78 ∨ v 5 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b68 : v 68 := u6x0 (d12485 v h) (neg2 b3) (neg2 b102) (neg2 b78) b5 (neg2 b232)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b199 : v 199 := u8x0 (d12486 v h) (neg2 b68) (neg2 b3) (neg2 b75) (neg2 b6) b160 b114 b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b19 : v 19 := u3x2 h.g28.c3742 (neg2 b197) (neg2 b75)
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b18 : ¬ v 18 := u4x0 h.g4.c372 (neg2 b19) (neg2 b26) (neg2 b27)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b50 : ¬ v 50 := u4x2 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b51)
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b158 : ¬ v 158 := u9x0 (d10912 v h) b49 b90 b50 b155 b114 b154 b34 b113
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  exact u4x4 h.g34.c4365 b122 b158 b194 b230

theorem d12488 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 156 ∨ ¬ v 68 ∨ ¬ v 158 ∨ v 155 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d12489 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 68 ∨ ¬ v 158 ∨ v 155 ∨ ¬ v 107 ∨ ¬ v 26 ∨ v 114 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b19 : v 19 := u3x2 h.g28.c3742 (neg2 b197) (neg2 b75)
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b18 : ¬ v 18 := u4x0 h.g4.c372 (neg2 b19) (neg2 b26) (neg2 b27)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b2 : v 2 := u5x0 (d12488 v h) b156 (neg2 b68) (neg2 b158) b155
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  exact u4x4 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b49) (neg2 b51)

theorem d12490 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 158 ∨ v 155 ∨ ¬ v 107 ∨ ¬ v 26 ∨ v 160 ∨ v 196 ∨ v 114 ∨ v 5 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b197 : ¬ v 197 := u8x0 (d12489 v h) (neg2 b68) (neg2 b158) b155 (neg2 b107) (neg2 b26) b114 (neg2 b27)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  exact u3x3 h.g26.c3510 (neg2 b161) (neg2 b75) b19

theorem d12491 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 78 ∨ v 5 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b3 : ¬ v 3 := u5x0 (d12487 v h) (neg2 b102) (neg2 b78) b5 (neg2 b232)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b68 : ¬ v 68 := u10x0 (d12490 v h) (neg2 b158) b155 (neg2 b107) (neg2 b26) b160 b196 b114 b5 (neg2 b27)
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  exact u4x4 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d12494 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 33 ∨ v 68 ∨ ¬ v 35 ∨ ¬ v 19 ∨ v 66 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b31 : v 31 := u5x3 h.g13.c1578 b25 b29 b66 b68
  exact u4x4 h.g6.c521 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d12495 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 17 ∨ v 68 ∨ ¬ v 35 ∨ ¬ v 19 ∨ ¬ v 78 ∨ v 66 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b21 : ¬ v 21 := u7x0 (d12494 v h) b33 b68 (neg2 b35) (neg2 b19) b66 (neg2 b232)
  have b23 : v 23 := u5x3 h.g12.c1334 b17 b21 b66 b68
  have b31 : ¬ v 31 := u4x3 h.g4.c381 (neg2 b19) (neg2 b23) (neg2 b27)
  have b39 : ¬ v 39 := u4x3 h.g4.c409 (neg2 b19) (neg2 b23) (neg2 b35)
  have b29 : v 29 := u5x1 h.g14.c1587 b25 (neg2 b78) b31 b68
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d12496 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 57 ∨ v 68 ∨ ¬ v 19 ∨ ¬ v 59 ∨ ¬ v 78 ∨ v 66 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b31 : ¬ v 31 := u4x3 h.g4.c381 (neg2 b19) (neg2 b23) (neg2 b27)
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b29 : v 29 := u5x1 h.g14.c1587 b25 (neg2 b78) b31 b68
  have b61 : v 61 := u5x1 h.g20.c2797 b57 b66 b63 b68
  exact u4x4 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59) (neg2 b61)

theorem d12497 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 68 ∨ ¬ v 35 ∨ ¬ v 59 ∨ ¬ v 74 ∨ ¬ v 78 ∨ v 66 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b33 : v 33 := u8x0 (d12495 v h) b17 b68 (neg2 b35) (neg2 b19) (neg2 b78) b66 (neg2 b232)
  have b57 : ¬ v 57 := u4x2 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b59)
  have b23 : ¬ v 23 := u8x0 (d12496 v h) b57 b68 (neg2 b19) (neg2 b59) (neg2 b78) b66 (neg2 b232)
  have b21 : v 21 := u5x1 h.g12.c1343 b17 (neg2 b74) b23 b68
  have b63 : v 63 := u8x4 (d8232 v h) b68 b17 b57 b23 b66 (neg2 b59) (neg2 b19)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b31 : ¬ v 31 := u4x1 h.g7.c605 (neg2 b27) (neg2 b59) (neg2 b63)
  exact u5x5 h.g13.c1578 b25 b29 b66 b31 b68

theorem d12498 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 35 ∨ ¬ v 106 ∨ ¬ v 78 ∨ v 80 ∨ v 66 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u8x0 (d12497 v h) b68 (neg2 b35) (neg2 b59) (neg2 b74) (neg2 b78) b66 (neg2 b232)
  have b57 : ¬ v 57 := u4x1 (d12281 v h) (neg2 b106) (neg2 b17) (neg2 b232)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b23 : ¬ v 23 := u8x0 (d12496 v h) b57 b68 (neg2 b19) (neg2 b59) (neg2 b78) b66 (neg2 b232)
  have b20 : v 20 := u5x0 h.g13.c1451 b77 (neg2 b74) b23 b80
  have b60 : ¬ v 60 := u4x3 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59)
  have b79 : v 79 := u5x3 h.g21.c2989 b60 b77 (neg2 b94) b80
  have b63 : v 63 := u5x3 h.g21.c2995 b60 b77 (neg2 b94) b80
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b39 : ¬ v 39 := u4x1 h.g8.c689 (neg2 b35) (neg2 b59) (neg2 b63)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  exact u5x5 h.g15.c1822 b33 b37 b66 b39 b68

theorem d12499 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 5 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b78 : v 78 := u4x0 (d12484 v h) b80 b5 (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b102 : ¬ v 102 := u4x0 (d12491 v h) (neg2 b78) b5 (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b19 : v 19 := u3x2 h.g31.c3966 (neg2 b232) (neg2 b74)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b68 : v 68 := u7x0 (d12498 v h) (neg2 b35) (neg2 b106) (neg2 b78) b80 b66 (neg2 b232)
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b60 : v 60 := u5x0 h.g21.c2989 b77 (neg2 b94) b79 b80
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  exact u4x4 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59) (neg2 b60)

theorem d12500 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ ¬ v 74 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b80 : v 80 := u3x0 (d12499 v h) b5 (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b110 : v 110 := u4x2 (d12462 v h) b102 b116 (neg2 b232)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  exact u4x4 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59) (neg2 b60)

theorem d12502 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 68 ∨ v 119 ∨ v 114 ∨ v 155 ∨ v 26 ∨ ¬ v 80 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  exact u8x8 (d12277 v h) (neg2 b80) b120 b156 b119 b155 b154 b26 b118

theorem d12503 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 37 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 78 ∨ ¬ v 70 ∨ ¬ v 19 ∨ v 5 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b40 : ¬ v 40 := u8x1 (d12431 v h) (neg2 b35) (neg2 b19) b79 (neg2 b6) (neg2 b70) b78 b77
  have b36 : ¬ v 36 := u8x0 (d12429 v h) (neg2 b19) b5 b79 (neg2 b75) (neg2 b6) b78 b77
  exact u5x5 h.g17.c2061 b36 b37 b78 b79 b40

theorem d12504 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b80 : v 80 := u3x0 (d12499 v h) b5 (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b102 : v 102 := u5x0 (d12500 v h) (neg2 b74) (neg2 b19) b5 (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b78 : ¬ v 78 := u4x1 (d12491 v h) (neg2 b102) b5 (neg2 b232)
  have b34 : ¬ v 34 := u5x1 (d11931 v h) (neg2 b74) (neg2 b102) (neg2 b35) (neg2 b232)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b26 : ¬ v 26 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b27)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b79 : v 79 := u9x0 (d12503 v h) b37 (neg2 b75) (neg2 b6) b78 (neg2 b70) (neg2 b19) b5 b77
  have b68 : ¬ v 68 := u8x1 (d12502 v h) (neg2 b79) b119 b114 b155 b26 (neg2 b80) b25
  have b3 : v 3 := u5x0 h.g10.c1093 b10 (neg2 b70) b67 b68
  exact u8x8 (d12482 v h) (neg2 b35) (neg2 b3) (neg2 b29) b68 (neg2 b6) b67 b66 (neg2 b27)

theorem d12505 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 70 ∨ v 67 ∨ ¬ v 35 ∨ v 66 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b3 : v 3 := u5x0 h.g10.c1093 b10 (neg2 b70) b67 b68
  exact u8x8 (d12482 v h) (neg2 b35) (neg2 b3) (neg2 b29) b68 (neg2 b6) b67 b66 (neg2 b27)

theorem d12506 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 19 ∨ v 5 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b80 : v 80 := u3x0 (d12499 v h) b5 (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b74 : ¬ v 74 := u4x0 (d12504 v h) (neg2 b19) b5 (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b40 : ¬ v 40 := u7x5 (d11847 v h) b5 b17 b21 (neg2 b19) (neg2 b75) (neg2 b232)
  exact u5x5 h.g15.c1818 b33 b37 b66 b67 b40

theorem d12507 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 5 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b80 : v 80 := u3x0 (d12499 v h) b5 (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b74 : ¬ v 74 := u4x0 (d12504 v h) (neg2 b19) b5 (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b3 : ¬ v 3 := u4x0 (d12506 v h) (neg2 b19) b5 (neg2 b232)
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b40 : ¬ v 40 := u8x7 (d11831 v h) b5 b3 b10 (neg2 b107) (neg2 b6) (neg2 b70) (neg2 b19)
  have b24 : ¬ v 24 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b19)
  have b33 : v 33 := u5x0 h.g15.c1818 b37 b66 b67 b40
  have b17 : v 17 := u5x0 h.g12.c1330 b21 b66 b67 b24
  exact u4x4 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d12508 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b80 : v 80 := u3x0 (d12499 v h) b5 (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b19 : ¬ v 19 := u3x0 (d12507 v h) b5 (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b76 : ¬ v 76 := u10x0 (d12269 v h) b161 b125 b197 (neg2 b102) b123 b159 b195 b19 (neg2 b232)
  have b68 : ¬ v 68 := u7x0 (d12481 v h) b197 b161 b125 (neg2 b102) b5 (neg2 b232)
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b35 : ¬ v 35 := u8x5 (d12505 v h) b68 (neg2 b6) (neg2 b29) (neg2 b70) b67 b66 (neg2 b27)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b81 : v 81 := u5x3 (d11883 v h) b35 b84 (neg2 b107) (neg2 b232)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b39 : v 39 := u5x3 h.g16.c1957 b35 (neg2 b81) b74 b76
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  exact u4x4 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33) (neg2 b39)

theorem d12509 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 80 ∨ ¬ v 102 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b48 : ¬ v 48 := u4x3 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b43)
  exact u5x5 h.g17.c2146 b41 b45 b66 (neg2 b87) b48

theorem d12510 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 83 ∨ ¬ v 29 ∨ ¬ v 58 ∨ ¬ v 33 ∨ v 67 ∨ v 35 ∨ v 74 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b58)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b64 : v 64 := u5x4 h.g20.c2802 b57 b61 (neg2 b94) b67
  have b40 : v 40 := u5x4 h.g16.c1983 b35 b37 b74 (neg2 b83)
  exact u4x4 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b58) (neg2 b64)

theorem d12511 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 102 ∨ ¬ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b107 : ¬ v 107 := u8x0 (d12509 v h) (neg2 b80) (neg2 b102) b67 b66 (neg2 b6) b35 (neg2 b232)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u10x0 (d12510 v h) (neg2 b26) (neg2 b83) (neg2 b29) (neg2 b58) (neg2 b33) b67 b35 b74 (neg2 b94)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b3 : v 3 := u5x0 h.g10.c1093 b10 (neg2 b70) b67 b68
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  exact u4x4 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57) (neg2 b60)

theorem d12512 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 10 ∨ ¬ v 29 ∨ v 80 ∨ v 155 ∨ ¬ v 102 ∨ ¬ v 33 ∨ v 67 ∨ v 35 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b60 : v 60 := u5x0 h.g21.c2989 b77 (neg2 b94) b79 b80
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b34 : ¬ v 34 := u10x0 (d12510 v h) (neg2 b26) (neg2 b83) (neg2 b29) (neg2 b58) (neg2 b33) b67 b35 b74 (neg2 b94)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b3 : v 3 := u5x0 h.g10.c1093 b10 (neg2 b70) b67 b68
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  exact u4x4 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57) (neg2 b60)

theorem d12513 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 156 ∨ ¬ v 84 ∨ ¬ v 83 ∨ ¬ v 29 ∨ v 155 ∨ ¬ v 58 ∨ ¬ v 33 ∨ v 67 ∨ v 35 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b34 : ¬ v 34 := u10x0 (d12510 v h) (neg2 b26) (neg2 b83) (neg2 b29) (neg2 b58) (neg2 b33) b67 b35 b74 (neg2 b94)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b262 : v 262 := u2x1 (d8055 v h) b261
  exact u2x2 h.g45.c6438 (neg2 b262) b158

theorem d12514 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 83 ∨ v 80 ∨ ¬ v 33 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u5x0 h.g16.c2008 b77 b78 (neg2 b83) b80
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b33) (neg2 b36)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b33) (neg2 b36)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  exact u4x4 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d12515 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 10 ∨ ¬ v 29 ∨ v 80 ∨ v 155 ∨ ¬ v 102 ∨ ¬ v 33 ∨ v 67 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b115 : ¬ v 115 := u11x0 (d12512 v h) b10 (neg2 b29) b80 b155 (neg2 b102) (neg2 b33) b67 b35 b74 (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b3 : v 3 := u5x0 h.g10.c1093 b10 (neg2 b70) b67 b68
  have b78 : v 78 := u7x0 (d12514 v h) (neg2 b3) (neg2 b17) (neg2 b83) b80 (neg2 b33) b77
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b34 : ¬ v 34 := u10x0 (d12510 v h) (neg2 b26) (neg2 b83) (neg2 b29) (neg2 b58) (neg2 b33) b67 b35 b74 (neg2 b94)
  have b156 : v 156 := u12x1 (d12513 v h) (neg2 b26) (neg2 b84) (neg2 b83) (neg2 b29) b155 (neg2 b58) (neg2 b33) b67 b35 b74 (neg2 b232)
  exact u3x3 h.g25.c3479 (neg2 b156) (neg2 b83) b34

theorem d12516 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 156 ∨ ¬ v 84 ∨ ¬ v 57 ∨ ¬ v 158 ∨ v 61 ∨ v 59 ∨ v 147 ∨ v 125 ∨ v 273 ∨ v 10 ∨ ¬ v 58 ∨ ¬ v 33 ∨ v 146 ∨ v 124 ∨ v 35 ∨ v 74 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b76 : v 76 := u5x4 h.g21.c2953 b59 b61 b74 b75
  have b73 : v 73 := u5x1 h.g16.c1925 b35 b74 b75 (neg2 b84)
  have b81 : ¬ v 81 := u5x1 h.g16.c1952 b35 b74 b75 (neg2 b84)
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b276 : v 276 := u6x2 (d12257 v h) b265 b266 b273 b10 b21
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7320 (neg2 b244) b21
  exact u5x5 h.g54.c7323 (neg2 b76) b365 b366 b367 b368

theorem d12517 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 102 ∨ ¬ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b80 : ¬ v 80 := u9x0 (d12511 v h) (neg2 b102) (neg2 b33) b67 b66 (neg2 b6) b35 b74 (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b83 : ¬ v 83 := u11x0 (d12515 v h) b10 (neg2 b29) b80 b155 (neg2 b102) (neg2 b33) b67 b35 b19 (neg2 b232)
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b115 : ¬ v 115 := u11x0 (d12512 v h) b10 (neg2 b29) b80 b155 (neg2 b102) (neg2 b33) b67 b35 b74 (neg2 b232)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b3 : v 3 := u5x0 h.g10.c1093 b10 (neg2 b70) b67 b68
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b17 : ¬ v 17 := u18x0 (d12516 v h) (neg2 b156) (neg2 b84) (neg2 b57) (neg2 b158) b61 b59 b147 b125 b273 b10 (neg2 b58) (neg2 b33) b146 b124 b35 b74 b19
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b75 : v 75 := u5x3 h.g21.c2908 b59 b73 (neg2 b94) b76
  have b18 : ¬ v 18 := u4x0 h.g4.c374 (neg2 b21) (neg2 b26) (neg2 b29)
  exact u3x3 h.g25.c3477 (neg2 b156) (neg2 b75) b18

theorem d12518 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 102 ∨ ¬ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b80 : ¬ v 80 := u9x0 (d12511 v h) (neg2 b102) (neg2 b33) b67 b66 (neg2 b6) b35 b74 (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b115 : ¬ v 115 := u11x0 (d12512 v h) b10 (neg2 b29) b80 b155 (neg2 b102) (neg2 b33) b67 b35 b74 (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b68 : v 68 := u11x0 (d12517 v h) (neg2 b26) (neg2 b29) (neg2 b102) (neg2 b33) b67 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u5x4 h.g10.c1094 b3 b10 (neg2 b70) b67
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b34 : v 34 := u5x0 h.g15.c1861 b69 b38 b71 b72
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b57 : ¬ v 57 := u4x2 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b58)
  have b326 : v 326 := u4x1 h.g50.c6992 (neg2 b94) b327 b328
  exact u2x2 (d8073 v h) (neg2 b326) b57

theorem d12519 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 156 ∨ v 115 ∨ v 155 ∨ ¬ v 6 ∨ v 114 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b158 : ¬ v 158 := u5x3 (d12488 v h) b2 b156 (neg2 b68) b155
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  exact u2x2 (d8055 v h) b261 b262

theorem d12522 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 57 ∨ ¬ v 2 ∨ ¬ v 84 ∨ ¬ v 3 ∨ v 78 ∨ v 80 ∨ ¬ v 58 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  have b51 : ¬ v 51 := u8x0 (d12459 v h) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77
  have b90 : ¬ v 90 := u3x1 h.g31.c3970 (neg2 b232) b51
  have b201 : ¬ v 201 := u2x0 h.g29.c3764 b90
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b41 : v 41 := u4x2 (d8040 v h) b204 b25 b57
  have b47 : v 47 := u5x2 h.g43.c6011 b31 b132 b204 b63
  exact u4x4 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41) (neg2 b47)

theorem d12523 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 84 ∨ ¬ v 3 ∨ v 78 ∨ v 80 ∨ ¬ v 33 ∨ v 35 ∨ v 74 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b73 : v 73 := u5x1 h.g16.c1931 b35 b74 b39 (neg2 b84)
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b33) (neg2 b36)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  exact u5x5 h.g13.c1442 b20 b77 b78 b23 b80

theorem d12524 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 84 ∨ ¬ v 3 ∨ v 78 ∨ v 80 ∨ ¬ v 58 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b57 : v 57 := u11x1 (d12522 v h) (neg2 b8) (neg2 b2) (neg2 b84) (neg2 b3) b78 b80 (neg2 b58) (neg2 b33) (neg2 b6) (neg2 b232)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  exact u5x5 h.g21.c2995 b60 b77 (neg2 b94) b63 b80

theorem d12525 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 102 ∨ ¬ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b80 : ¬ v 80 := u9x0 (d12511 v h) (neg2 b102) (neg2 b33) b67 b66 (neg2 b6) b35 b74 (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b285 : ¬ v 285 := u2x0 (d8063 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b115 : ¬ v 115 := u11x0 (d12512 v h) b10 (neg2 b29) b80 b155 (neg2 b102) (neg2 b33) b67 b35 b74 (neg2 b232)
  have b26 : ¬ v 26 := u10x0 (d12518 v h) (neg2 b29) (neg2 b102) (neg2 b33) b67 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b68 : ¬ v 68 := u7x0 (d12519 v h) b156 b115 b155 (neg2 b6) b114 (neg2 b5)
  have b3 : v 3 := u5x0 h.g10.c1093 b10 (neg2 b70) b67 b68
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b14 : ¬ v 14 := u9x0 (d12523 v h) (neg2 b84) (neg2 b3) b78 b80 (neg2 b33) b35 b74 b77
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b51 : ¬ v 51 := u8x0 (d12459 v h) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77
  have b2 : ¬ v 2 := u10x0 (d12524 v h) (neg2 b8) (neg2 b84) (neg2 b3) b78 b80 (neg2 b58) (neg2 b33) (neg2 b6) (neg2 b232)
  have b90 : ¬ v 90 := u3x1 h.g31.c3970 (neg2 b232) b51
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b201 : ¬ v 201 := u2x0 h.g29.c3764 b90
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b240 : v 240 := u5x4 h.g35.c4537 b26 b132 (neg2 b158) b204
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b288 : ¬ v 288 := u3x0 h.g47.c6656 (neg2 b240) b28
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b63 : ¬ v 63 := u4x3 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b58)
  have b194 : ¬ v 194 := u13x0 (d9402 v h) b78 b344 b288 b372 b36 b285 b369 b341 b370 b286 b342 b26
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  exact u5x5 h.g43.c5849 b14 b122 b47 b194 b63

theorem d12526 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 68 ∨ v 80 ∨ ¬ v 102 ∨ ¬ v 6 ∨ v 114 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  exact u7x7 (d12519 v h) (neg2 b68) b156 b115 b155 (neg2 b6) b114 (neg2 b5)

theorem d12527 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 373 ∨ v 327 ∨ ¬ v 158 ∨ ¬ v 11 ∨ v 59 ∨ v 4 ∨ v 71 ∨ ¬ v 58 ∨ ¬ v 33 ∨ ¬ v 6 ∨ v 35 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b326 : v 326 := u4x1 h.g50.c6992 (neg2 b94) b327 b328
  have b57 : v 57 := u2x1 (d8073 v h) (neg2 b326)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b72 : v 72 := u5x4 h.g15.c1861 b34 b69 b38 b71
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b194 : ¬ v 194 := u5x2 (d11181 v h) b4 (neg2 b72) b3 b12
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  exact u7x7 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)

theorem d12528 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b80 : ¬ v 80 := u9x0 (d12511 v h) (neg2 b102) (neg2 b33) b67 b66 (neg2 b6) b35 b74 (neg2 b232)
  have b29 : ¬ v 29 := u9x0 (d12525 v h) (neg2 b102) (neg2 b33) b67 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b68 : v 68 := u5x4 h.g13.c1572 b25 b29 b66 b67
  have b32 : v 32 := u5x4 h.g13.c1574 b25 b29 b66 b67
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b27) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b71 : ¬ v 71 := u9x0 (d11790 v h) b148 b182 b254 b218 b217 b181 b16 b253
  have b26 : v 26 := u7x0 (d12526 v h) (neg2 b68) b80 (neg2 b102) (neg2 b6) b114 (neg2 b232)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b64 : ¬ v 64 := u4x3 h.g7.c601 (neg2 b26) (neg2 b32) (neg2 b58)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b373 : ¬ v 373 := u2x0 h.g55.c7357 b184
  have b1 : ¬ v 1 := u13x0 (d12527 v h) b373 b327 (neg2 b158) (neg2 b11) b59 b4 b71 (neg2 b58) (neg2 b33) (neg2 b6) b35 (neg2 b232)
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b57 : ¬ v 57 := u4x2 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b58)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  have b61 : v 61 := u5x1 h.g20.c2802 b57 (neg2 b94) b67 b64
  have b37 : v 37 := u5x1 h.g16.c1983 b35 b74 (neg2 b83) b40
  exact u4x4 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58) (neg2 b61)

theorem d12529 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 192 ∨ v 156 ∨ v 79 ∨ ¬ v 68 ∨ ¬ v 18 ∨ v 190 ∨ v 154 ∨ v 155 ∨ v 191 ∨ ¬ v 73 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 60 ∨ ¬ v 2 ∨ ¬ v 33 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b7 : ¬ v 7 := u4x1 h.g2.c177 (neg2 b2) (neg2 b58) (neg2 b60)
  have b20 : ¬ v 20 := u4x1 h.g5.c485 (neg2 b18) (neg2 b58) (neg2 b60)
  have b11 : v 11 := u5x2 h.g10.c967 b7 b77 b79 (neg2 b68)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b80 : v 80 := u5x4 h.g13.c1481 b20 (neg2 b73) b22 b79
  have b24 : v 24 := u5x4 h.g13.c1483 b20 (neg2 b73) b22 b79
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b64 : ¬ v 64 := u4x3 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b58)
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  exact u5x5 h.g44.c6210 b16 b40 b158 b194 b64

theorem d12530 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 58 ∨ ¬ v 83 ∨ ¬ v 68 ∨ v 34 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b167 : ¬ v 167 := u3x0 h.g26.c3549 (neg2 b68) b7
  have b203 : ¬ v 203 := u3x0 h.g29.c3781 (neg2 b68) b7
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  exact u5x5 h.g36.c4584 b26 b34 b168 b204 b58

theorem d12531 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 158 ∨ v 8 ∨ v 192 ∨ v 228 ∨ v 79 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 227 ∨ v 191 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b16 : v 16 := u5x4 h.g11.c1212 b8 b77 b12 b79
  have b80 : v 80 := u5x4 h.g11.c1237 b8 (neg2 b69) b12 b79
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b20 : v 20 := u5x0 h.g13.c1456 b77 b22 b79 b24
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  exact u5x5 h.g38.c4989 b8 b36 b158 b194 b230

theorem d12532 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 253 ∨ ¬ v 83 ∨ v 217 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b32 : ¬ v 32 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b40 : ¬ v 40 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b33)
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b255 : ¬ v 255 := u3x0 h.g33.c4117 (neg2 b83) b40
  have b183 : ¬ v 183 := u3x0 h.g27.c3653 (neg2 b83) b40
  have b219 : ¬ v 219 := u3x0 h.g30.c3885 (neg2 b83) b40
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d12533 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 210 ∨ v 174 ∨ v 246 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b247 : ¬ v 247 := u3x0 h.g32.c4063 (neg2 b68) b11
  have b211 : ¬ v 211 := u3x0 h.g30.c3831 (neg2 b68) b11
  have b175 : ¬ v 175 := u3x0 h.g27.c3599 (neg2 b68) b11
  exact u7x7 (d11504 v h) b11 b210 b174 b246 b175 b211 b247

theorem d12534 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 73 ∨ ¬ v 60 ∨ ¬ v 78 ∨ ¬ v 101 ∨ ¬ v 33 ∨ ¬ v 6 ∨ v 114 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b191 : ¬ v 191 := u3x0 h.g28.c3702 (neg2 b78) b26
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b217 : ¬ v 217 := u4x0 (d10790 v h) (neg2 b6) (neg2 b69) (neg2 b5)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b58 : ¬ v 58 := u17x0 (d12529 v h) b192 b156 b79 (neg2 b68) (neg2 b18) b190 b154 b155 b191 (neg2 b73) b26 (neg2 b3) (neg2 b60) (neg2 b2) (neg2 b33) b77
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b8 : ¬ v 8 := u11x0 (d12530 v h) b58 (neg2 b83) (neg2 b68) b34 b26 (neg2 b3) (neg2 b78) (neg2 b33) (neg2 b6) (neg2 b232)
  have b16 : ¬ v 16 := u9x0 (d12532 v h) b253 (neg2 b83) b217 (neg2 b3) (neg2 b78) (neg2 b33) (neg2 b6) (neg2 b232)
  have b12 : v 12 := u5x2 h.g11.c1239 b8 (neg2 b69) b79 b16
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b246 : ¬ v 246 := u3x0 h.g32.c4059 (neg2 b83) b38
  have b174 : ¬ v 174 := u3x0 h.g27.c3595 (neg2 b83) b38
  have b210 : ¬ v 210 := u3x0 h.g29.c3827 (neg2 b83) b38
  have b11 : v 11 := u5x0 (d12533 v h) b210 b174 b246 (neg2 b68)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d12535 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 8 ∨ v 79 ∨ ¬ v 83 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 227 ∨ v 155 ∨ v 191 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b158 : v 158 := u15x1 (d12531 v h) (neg2 b11) b8 b192 b228 b79 (neg2 b18) (neg2 b17) b227 b191 (neg2 b2) (neg2 b69) (neg2 b33) (neg2 b6) (neg2 b232)
  have b80 : v 80 := u5x4 h.g11.c1237 b8 (neg2 b69) b12 b79
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  exact u3x3 h.g26.c3486 (neg2 b157) (neg2 b80) b26

theorem d12536 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 83 ∨ v 217 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b253 : v 253 := u9x1 (d12532 v h) (neg2 b16) (neg2 b83) b217 (neg2 b3) (neg2 b78) (neg2 b33) (neg2 b6) (neg2 b232)
  exact u2x2 (d7965 v h) (neg2 b253) b15

theorem d12537 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 210 ∨ v 174 ∨ v 246 ∨ v 30 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  exact u7x7 (d11504 v h) b11 b210 b174 b246 b175 b211 b247

theorem d12538 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 79 ∨ v 16 ∨ ¬ v 83 ∨ ¬ v 18 ∨ v 227 ∨ v 155 ∨ v 191 ∨ ¬ v 73 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b11 : ¬ v 11 := u14x0 (d12535 v h) b8 b79 (neg2 b83) (neg2 b18) (neg2 b17) b227 b155 b191 (neg2 b2) (neg2 b69) (neg2 b33) (neg2 b6) (neg2 b232)
  have b12 : v 12 := u5x2 h.g11.c1239 b8 (neg2 b69) b79 b16
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b246 : ¬ v 246 := u3x0 h.g32.c4059 (neg2 b83) b38
  have b174 : ¬ v 174 := u3x0 h.g27.c3595 (neg2 b83) b38
  have b210 : ¬ v 210 := u3x0 h.g29.c3827 (neg2 b83) b38
  have b80 : ¬ v 80 := u6x0 (d12537 v h) b210 b174 b246 b30 b11
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b20 : v 20 := u5x0 h.g13.c1481 (neg2 b73) b22 b79 b80
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d12539 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 20 ∨ v 7 ∨ v 79 ∨ v 9 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b24 : v 24 := u5x4 h.g13.c1483 b20 (neg2 b73) b22 b79
  have b15 : v 15 := u5x4 h.g10.c1022 b7 b9 b11 b79
  exact u4x4 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18) (neg2 b24)

theorem d12540 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 12 ∨ v 20 ∨ v 7 ∨ v 79 ∨ ¬ v 83 ∨ v 9 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 190 ∨ v 226 ∨ v 154 ∨ v 227 ∨ v 155 ∨ v 191 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 33 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b15 : v 15 := u5x4 h.g10.c1022 b7 b9 b11 b79
  have b80 : v 80 := u4x0 (d7916 v h) b7 b79 b11
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b22 : v 22 := u5x2 h.g13.c1456 b20 b77 b79 b24
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d12541 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 16 ∨ ¬ v 83 ∨ v 9 ∨ ¬ v 18 ∨ v 227 ∨ v 155 ∨ v 191 ∨ ¬ v 73 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u14x0 (d12538 v h) b79 b16 (neg2 b83) (neg2 b18) b227 b155 b191 (neg2 b73) (neg2 b2) (neg2 b69) (neg2 b33) (neg2 b6) (neg2 b232)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b12 : ¬ v 12 := u11x0 (d12539 v h) b20 b7 b79 b9 (neg2 b18) (neg2 b73) (neg2 b3) (neg2 b2) (neg2 b6) (neg2 b5)
  have b11 : v 11 := u19x0 (d12540 v h) b12 b20 b7 b79 (neg2 b83) b9 (neg2 b18) (neg2 b17) b190 b226 b154 b227 b155 b191 b26 (neg2 b2) (neg2 b33) b77
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b24 : v 24 := u5x4 h.g13.c1483 b20 (neg2 b73) b22 b79
  have b80 : v 80 := u5x4 h.g13.c1481 b20 (neg2 b73) b22 b79
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g44.c6208 b16 b40 b158 b194 b230

theorem d12542 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 29 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 78 ∨ v 113 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 33 ∨ ¬ v 6 ∨ v 35 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b191 : ¬ v 191 := u3x0 h.g28.c3702 (neg2 b78) b26
  have b217 : ¬ v 217 := u4x0 (d10790 v h) (neg2 b6) (neg2 b69) (neg2 b5)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b16 : ¬ v 16 := u8x0 (d12536 v h) (neg2 b83) b217 (neg2 b3) (neg2 b78) (neg2 b33) (neg2 b6) (neg2 b232)
  have b181 : ¬ v 181 := u3x0 h.g27.c3634 (neg2 b69) b16
  have b253 : ¬ v 253 := u3x0 h.g33.c4098 (neg2 b69) b16
  have b79 : v 79 := u14x0 (d12541 v h) b16 (neg2 b83) b9 (neg2 b18) b227 b155 b191 (neg2 b73) (neg2 b2) (neg2 b69) (neg2 b33) (neg2 b6) (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b37 : v 37 := u5x1 h.g16.c1982 b35 b74 (neg2 b83) (neg2 b84)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b148 : ¬ v 148 := u5x1 h.g44.c6181 b16 b158 b194 b230
  have b40 : v 40 := u5x1 h.g44.c6208 b16 b158 b194 b230
  have b32 : ¬ v 32 := u4x1 h.g6.c529 (neg2 b29) (neg2 b37) (neg2 b40)
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d12543 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 37 ∨ v 230 ∨ v 194 ∨ v 158 ∨ ¬ v 79 ∨ v 148 ∨ ¬ v 29 ∨ v 217 ∨ ¬ v 78 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b181 : ¬ v 181 := u3x0 h.g27.c3634 (neg2 b69) b16
  have b253 : ¬ v 253 := u3x0 h.g33.c4098 (neg2 b69) b16
  have b40 : v 40 := u5x1 h.g44.c6208 b16 b158 b194 b230
  have b32 : ¬ v 32 := u4x1 h.g6.c529 (neg2 b29) (neg2 b37) (neg2 b40)
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d12544 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 229 ∨ v 193 ∨ v 157 ∨ v 148 ∨ ¬ v 29 ∨ v 190 ∨ v 226 ∨ v 154 ∨ v 26 ∨ ¬ v 78 ∨ ¬ v 69 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b191 : ¬ v 191 := u3x0 h.g28.c3702 (neg2 b78) b26
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b217 : ¬ v 217 := u4x0 (d10790 v h) (neg2 b6) (neg2 b69) (neg2 b5)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b16 : v 16 := u11x0 (d12543 v h) (neg2 b37) b230 b194 b158 (neg2 b79) b148 (neg2 b29) b217 (neg2 b78) (neg2 b69)
  have b32 : ¬ v 32 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d12553 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 79 ∨ v 80 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b12 : v 12 := u5x2 h.g11.c1237 b8 (neg2 b69) b79 b80
  have b22 : v 22 := u5x2 h.g13.c1481 b20 (neg2 b73) b79 b80
  exact u4x4 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

theorem d12554 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b102 : ¬ v 102 := u8x0 (d12528 v h) (neg2 b33) b67 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b110 : v 110 := u4x1 (d9175 v h) b102 b106 b109
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b68 : ¬ v 68 := u9x0 (d12534 v h) (neg2 b73) (neg2 b60) (neg2 b78) (neg2 b101) (neg2 b33) (neg2 b6) b114 (neg2 b232)
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b83 : ¬ v 83 := u13x0 (d12542 v h) (neg2 b29) (neg2 b18) (neg2 b73) (neg2 b78) b113 (neg2 b2) (neg2 b69) (neg2 b33) (neg2 b6) b35 b74 (neg2 b232)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b79 : ¬ v 79 := u14x0 (d12544 v h) b229 b193 b157 b148 (neg2 b29) b190 b226 b154 b26 (neg2 b78) (neg2 b69) (neg2 b6) (neg2 b232)
  have b7 : ¬ v 7 := u9x0 (d12553 v h) b79 b80 (neg2 b18) (neg2 b73) (neg2 b2) (neg2 b69) (neg2 b6) (neg2 b5)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b20 : v 20 := u5x0 h.g13.c1481 (neg2 b73) b22 b79 b80
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d12555 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ v 22 ∨ v 12 ∨ ¬ v 73 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b20 : v 20 := u5x0 h.g13.c1481 (neg2 b73) b22 b79 b80
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d12556 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 61 ∨ ¬ v 36 ∨ v 189 ∨ v 153 ∨ v 225 ∨ v 79 ∨ v 22 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 60 ∨ ¬ v 2 ∨ v 67 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b57 : ¬ v 57 := u4x2 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b60)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b64 : v 64 := u5x4 h.g20.c2802 b57 b61 (neg2 b94) b67
  have b24 : v 24 := u5x4 h.g13.c1456 b20 b77 b22 b79
  have b40 : ¬ v 40 := u4x1 h.g8.c694 (neg2 b36) (neg2 b60) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

end Cached8101.EightSquare
