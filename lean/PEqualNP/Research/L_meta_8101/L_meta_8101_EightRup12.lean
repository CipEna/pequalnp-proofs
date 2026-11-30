import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup11

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d11406 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 1 ∨ ¬ v 39 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b38 : ¬ v 38 := u10x0 (d11404 v h) b3 b1 (neg2 b39) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b49 : v 49 := u11x1 (d11403 v h) b38 b3 b1 (neg2 b39) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b51 : ¬ v 51 := u4x1 h.g9.c758 (neg2 b49) (neg2 b57) (neg2 b59)
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  have b40 : ¬ v 40 := u9x0 (d11405 v h) b55 b51 (neg2 b49) b31 b27 b73 (neg2 b25) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1947 b35 b73 b38 b40
  have b75 : v 75 := u5x3 h.g16.c1944 b35 b73 b38 b40
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b30 : ¬ v 30 := u8x0 (d11401 v h) (neg2 b75) b72 (neg2 b17) b69 b63 (neg2 b57) (neg2 b25)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b26 : v 26 := u5x0 h.g14.c1623 b69 b30 b31 b72
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : v 74 := u5x2 h.g19.c2582 b51 b73 b55 b56
  exact u5x5 h.g12.c1371 b18 b69 (neg2 b74) b23 (neg2 b76)

theorem d11407 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 38 ∨ v 1 ∨ ¬ v 39 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u9x0 (d11406 v h) b1 (neg2 b39) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b83 : ¬ v 83 := u5x3 h.g16.c1947 b35 b73 b38 b40
  have b75 : v 75 := u5x3 h.g16.c1944 b35 b73 b38 b40
  have b70 : ¬ v 70 := u5x2 h.g10.c1128 b6 b73 b14 b16
  have b74 : v 74 := u5x2 h.g10.c1119 b6 b73 b14 b16
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b17 : v 17 := u5x0 (d10984 v h) (neg2 b74) b115 (neg2 b76) b113
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b19 : ¬ v 19 := u4x1 h.g5.c478 (neg2 b17) (neg2 b57) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  exact u5x5 h.g43.c5912 b23 b127 b163 b199 b63

theorem d11408 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 1 ∨ ¬ v 39 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : v 3 := u9x0 (d11406 v h) b1 (neg2 b39) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b32 : ¬ v 32 := u10x0 (d11407 v h) b38 b1 (neg2 b39) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b74 : v 74 := u5x2 h.g14.c1688 b27 b73 b31 b32
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b72 : ¬ v 72 := u5x4 h.g10.c1136 b6 b73 b12 b14
  have b16 : v 16 := u5x4 h.g10.c1137 b6 b73 b12 b14
  have b40 : ¬ v 40 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1947 b35 b73 b38 b40
  have b75 : v 75 := u5x3 h.g16.c1944 b35 b73 b38 b40
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b17 : v 17 := u5x0 (d10984 v h) (neg2 b74) b115 (neg2 b76) b113
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b19 : ¬ v 19 := u4x1 h.g5.c478 (neg2 b17) (neg2 b57) (neg2 b59)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b69 : v 69 := u8x4 (d11401 v h) (neg2 b30) (neg2 b75) b72 (neg2 b17) b63 (neg2 b57) (neg2 b25)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b163 : v 163 := u11x2 (d11284 v h) b19 b22 b198 b234 b231 (neg2 b75) (neg2 b74) (neg2 b30) b38 (neg2 b25)
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d11409 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 39 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b3 : v 3 := u9x0 (d11406 v h) b1 (neg2 b39) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b38 : v 38 := u9x0 (d11408 v h) b1 (neg2 b39) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b16 : v 16 := u5x4 h.g10.c1137 b6 b73 b12 b14
  exact u4x4 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25) (neg2 b32)

theorem d11410 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 70 ∨ v 198 ∨ v 19 ∨ v 195 ∨ ¬ v 199 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  exact u3x3 h.g28.c3742 (neg2 b197) (neg2 b75) b19

theorem d11411 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 5 ∨ v 13 ∨ ¬ v 1 ∨ v 31 ∨ v 27 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b32 : v 32 := u5x4 h.g14.c1688 b27 b73 b74 b31
  have b15 : v 15 := u5x4 h.g9.c875 b5 b73 b74 b13
  exact u4x4 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25) (neg2 b32)

theorem d11412 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b1 : v 1 := u8x0 (d11409 v h) (neg2 b39) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u7x0 (d11410 v h) (neg2 b70) b198 b19 b195 (neg2 b199) b105
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b74 : v 74 := u8x0 (d11411 v h) b5 b13 (neg2 b1) b31 b27 b73 (neg2 b25)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b75 : ¬ v 75 := u3x1 h.g28.c3742 (neg2 b197) b19
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b79 : ¬ v 79 := u3x1 h.g28.c3743 (neg2 b197) b27
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  have b113 : ¬ v 113 := u4x0 (d11107 v h) (neg2 b109) (neg2 b7) (neg2 b33)
  have b81 : ¬ v 81 := u3x1 h.g22.c3164 (neg2 b109) b36
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b17 : v 17 := u5x0 (d10984 v h) (neg2 b74) b115 (neg2 b76) b113
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b38 : v 38 := u5x2 h.g16.c1943 b35 b73 b75 (neg2 b84)
  have b30 : v 30 := u5x2 h.g14.c1623 b26 b69 b31 b72
  exact u4x4 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33) (neg2 b38)

theorem d11413 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 19 ∨ ¬ v 1 ∨ v 39 ∨ v 27 ∨ v 35 ∨ ¬ v 76 ∨ v 105 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : ¬ v 75 := u3x1 h.g28.c3742 (neg2 b197) b19
  have b83 : ¬ v 83 := u3x1 h.g28.c3744 (neg2 b197) b35
  have b79 : ¬ v 79 := u3x1 h.g28.c3743 (neg2 b197) b27
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  have b113 : ¬ v 113 := u4x0 (d11107 v h) (neg2 b109) (neg2 b7) (neg2 b33)
  have b81 : ¬ v 81 := u3x1 h.g22.c3164 (neg2 b109) b36
  have b17 : v 17 := u5x0 (d10984 v h) (neg2 b74) b115 (neg2 b76) b113
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b37 : v 37 := u5x1 h.g17.c2066 b36 b78 b39 (neg2 b84)
  have b21 : v 21 := u5x1 h.g13.c1491 b20 b78 b79 (neg2 b76)
  exact u4x4 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33) (neg2 b37)

theorem d11414 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : ¬ v 39 := u7x0 (d11412 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : ¬ v 197 := u9x0 (d11413 v h) b19 (neg2 b1) b39 b27 b35 (neg2 b76) b105 (neg2 b33)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b74 : ¬ v 74 := u3x1 h.g28.c3734 (neg2 b196) b19
  have b40 : v 40 := u5x4 h.g16.c1932 b35 b73 b74 b39
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b31 : v 31 := u5x3 h.g14.c1688 b27 b73 b74 b32
  have b13 : v 13 := u5x3 h.g9.c875 b5 b73 b74 b15
  exact u4x4 h.g0.c62 (neg2 b1) (neg2 b13) (neg2 b25) (neg2 b31)

theorem d11415 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 19 ∨ v 113 ∨ v 39 ∨ v 35 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u3x1 h.g28.c3734 (neg2 b196) b19
  have b82 : ¬ v 82 := u3x1 h.g28.c3736 (neg2 b196) b35
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b84 : ¬ v 84 := u5x4 h.g16.c1931 b35 b73 b74 b39
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d11416 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u7x0 (d11414 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b39 : ¬ v 39 := u7x0 (d11412 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b40 : v 40 := u5x4 h.g16.c1932 b35 b73 b74 b39
  have b84 : ¬ v 84 := u5x4 h.g16.c1931 b35 b73 b74 b39
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b31 : v 31 := u5x3 h.g14.c1688 b27 b73 b74 b32
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b3 : v 3 := u3x2 h.g23.c3203 (neg2 b114) (neg2 b70)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  exact u5x5 h.g10.c1128 b6 b73 (neg2 b70) b14 b16

theorem d11418 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 31 ∨ v 62 ∨ v 30 ∨ v 26 ∨ v 58 ∨ ¬ v 107 ∨ ¬ v 59 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b72 : ¬ v 72 := u5x4 h.g10.c1127 b6 b73 (neg2 b70) b14
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b61 : v 61 := u5x1 h.g21.c2896 b58 b62 b63 b72
  have b29 : v 29 := u5x1 h.g14.c1671 b26 b30 b71 b72
  exact u4x4 h.g7.c592 (neg2 b25) (neg2 b29) (neg2 b57) (neg2 b61)

theorem d11419 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 17 ∨ ¬ v 116 ∨ ¬ v 18 ∨ ¬ v 107 ∨ ¬ v 59 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b3 : ¬ v 3 := u11x0 (d11418 v h) (neg2 b31) b62 b30 b26 b58 (neg2 b107) (neg2 b59) (neg2 b57) b73 (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  exact u9x9 (d11139 v h) (neg2 b57) b72 (neg2 b17) (neg2 b18) b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)

theorem d11420 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 19 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : v 74 := u7x0 (d11416 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b39 : ¬ v 39 := u7x0 (d11412 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11414 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b196 : ¬ v 196 := u6x0 (d11415 v h) b19 b113 b39 b35 b73
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b17 : v 17 := u5x0 (d10984 v h) (neg2 b74) b115 (neg2 b76) b113
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b38 : v 38 := u5x2 h.g16.c1949 b35 b73 b39 (neg2 b84)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : ¬ v 31 := u11x0 (d11419 v h) (neg2 b38) (neg2 b17) (neg2 b116) (neg2 b18) (neg2 b107) (neg2 b59) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b80 : ¬ v 80 := u5x4 h.g15.c1705 b27 b73 b30 b31
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u5x5 h.g44.c6235 b24 b127 b163 b199 b235

theorem d11421 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 26 ∨ v 58 ∨ v 64 ∨ v 62 ∨ v 30 ∨ v 31 ∨ v 114 ∨ v 113 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b71 : v 71 := u5x3 h.g20.c2838 b58 b69 b62 b64
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d11422 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 38 ∨ ¬ v 17 ∨ v 31 ∨ ¬ v 106 ∨ v 114 ∨ v 113 ∨ v 39 ∨ ¬ v 59 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b64 : ¬ v 64 := u4x3 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57)
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b3 : v 3 := u9x0 (d11421 v h) b26 b58 b64 b62 b30 b31 b114 b113
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b71 : ¬ v 71 := u5x3 h.g10.c1134 b6 b73 b12 b16
  have b61 : v 61 := u5x1 h.g20.c2874 b58 b70 b71 b64
  have b37 : v 37 := u5x1 h.g16.c1905 b34 b70 b39 b40
  exact u4x4 h.g8.c676 (neg2 b33) (neg2 b37) (neg2 b57) (neg2 b61)

theorem d11423 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 17 ∨ v 31 ∨ v 19 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u8x0 (d11420 v h) b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b74 : v 74 := u7x0 (d11416 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11414 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b39 : ¬ v 39 := u7x0 (d11412 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b18 : ¬ v 18 := u13x0 (d11422 v h) (neg2 b38) (neg2 b17) b31 (neg2 b106) b114 b113 b39 (neg2 b59) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b102 : ¬ v 102 := u3x0 h.g22.c3104 (neg2 b74) b18
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b14 : v 14 := u5x3 h.g10.c1137 b6 b73 b12 b16
  have b75 : v 75 := u5x3 h.g10.c1131 b6 b73 b12 b16
  have b71 : ¬ v 71 := u5x3 h.g10.c1134 b6 b73 b12 b16
  have b23 : v 23 := u20x1 (d11078 v h) b70 b19 (neg2 b17) b113 b124 b119 b114 (neg2 b74) b231 b39 (neg2 b75) b71 (neg2 b38) b159 b6 (neg2 b3) b35 (neg2 b25) (neg2 b33)
  exact u4x4 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d11424 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 161 ∨ v 22 ∨ ¬ v 30 ∨ ¬ v 40 ∨ v 38 ∨ v 19 ∨ ¬ v 74 ∨ ¬ v 59 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b75 : v 75 := u5x3 h.g10.c1131 b6 b73 b12 b16
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u11x11 (d11284 v h) b19 b22 b163 b198 b234 b231 (neg2 b75) (neg2 b74) (neg2 b30) b38 (neg2 b25)

theorem d11425 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 31 ∨ v 19 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u8x0 (d11420 v h) b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u7x0 (d11416 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11414 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b39 : ¬ v 39 := u7x0 (d11412 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b38 : ¬ v 38 := u10x0 (d11423 v h) (neg2 b17) b31 b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b84 : ¬ v 84 := u5x4 h.g16.c1949 b35 b73 b38 b39
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b69 : ¬ v 69 := u13x0 (d11424 v h) b161 b22 (neg2 b30) (neg2 b40) b38 b19 (neg2 b74) (neg2 b59) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b71 : v 71 := u5x3 h.g20.c2838 b58 b69 b62 b64
  exact u3x3 h.g23.c3211 (neg2 b115) (neg2 b71) b3

theorem d11426 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 30 ∨ ¬ v 40 ∨ v 38 ∨ ¬ v 115 ∨ ¬ v 106 ∨ ¬ v 59 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b72 : v 72 := u7x1 (d11222 v h) b71 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b58 : v 58 := u5x0 h.g20.c2838 b69 b62 b71 b64
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : ¬ v 42 := u4x1 h.g8.c729 (neg2 b41) (neg2 b57) (neg2 b58)
  have b48 : ¬ v 48 := u4x3 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41)
  exact u5x5 h.g17.c2215 b42 (neg2 b85) b46 b71 b48

theorem d11427 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 75 ∨ ¬ v 115 ∨ v 31 ∨ ¬ v 106 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b39 : ¬ v 39 := u7x0 (d11412 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b3 : v 3 := u10x0 (d11426 v h) (neg2 b30) (neg2 b40) b38 (neg2 b115) (neg2 b106) (neg2 b59) (neg2 b57) (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  exact u5x5 h.g10.c1131 b6 b73 b12 b75 b16

theorem d11428 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 32 ∨ ¬ v 38 ∨ v 75 ∨ ¬ v 59 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  exact u5x5 h.g10.c1131 b6 b73 b12 b75 b16

theorem d11429 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 19 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u8x0 (d11420 v h) b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u7x0 (d11416 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11414 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b17 : ¬ v 17 := u9x0 (d11425 v h) b31 b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b38 : v 38 := u11x0 (d11427 v h) b75 (neg2 b115) b31 (neg2 b106) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b64 : ¬ v 64 := u4x3 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57)
  have b3 : ¬ v 3 := u9x0 (d11428 v h) (neg2 b32) (neg2 b38) b75 (neg2 b59) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b58 : v 58 := u5x0 h.g20.c2838 b69 b62 b71 b64
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b42 : ¬ v 42 := u4x1 h.g8.c729 (neg2 b41) (neg2 b57) (neg2 b58)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  exact u5x5 h.g17.c2215 b42 (neg2 b85) b46 b71 b48

theorem d11430 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 21 ∨ v 75 ∨ ¬ v 115 ∨ v 63 ∨ ¬ v 106 ∨ ¬ v 74 ∨ v 39 ∨ ¬ v 59 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b32 : v 32 := u5x4 h.g14.c1700 b27 b73 b30 b75
  have b80 : ¬ v 80 := u5x4 h.g14.c1699 b27 b73 b30 b75
  have b64 : ¬ v 64 := u4x3 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57)
  have b3 : ¬ v 3 := u9x0 (d11428 v h) (neg2 b32) (neg2 b38) b75 (neg2 b59) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b58 : v 58 := u5x0 h.g20.c2844 b69 b62 b63 b64
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b18 : v 18 := u5x0 h.g12.c1365 b69 (neg2 b74) b71 (neg2 b76)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b72 : v 72 := u5x4 h.g14.c1617 b26 b69 b30 b71
  have b60 : v 60 := u5x0 h.g21.c3042 b61 b78 b63 b64
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b36 : ¬ v 36 := u4x1 h.g8.c675 (neg2 b33) (neg2 b57) (neg2 b60)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b77 : v 77 := u5x1 h.g16.c2011 b36 b78 b39 b80
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11431 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 19 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b31 : v 31 := u8x0 (d11429 v h) b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u8x0 (d11420 v h) b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u7x0 (d11416 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11414 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b39 : ¬ v 39 := u7x0 (d11412 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b38 : ¬ v 38 := u13x0 (d11430 v h) (neg2 b21) b75 (neg2 b115) b63 (neg2 b106) (neg2 b74) b39 (neg2 b59) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b30 : v 30 := u5x2 h.g14.c1700 b27 b73 b75 b32
  have b3 : v 3 := u10x0 (d11426 v h) (neg2 b30) (neg2 b40) b38 (neg2 b115) (neg2 b106) (neg2 b59) (neg2 b57) (neg2 b25) (neg2 b33)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  exact u5x5 h.g10.c1137 b6 b73 b12 b14 b16

theorem d11432 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 115 ∨ ¬ v 40 ∨ v 38 ∨ ¬ v 31 ∨ ¬ v 106 ∨ ¬ v 59 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : v 3 := u10x0 (d11426 v h) (neg2 b30) (neg2 b40) b38 (neg2 b115) (neg2 b106) (neg2 b59) (neg2 b57) (neg2 b25) (neg2 b33)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  exact u5x5 h.g10.c1137 b6 b73 b12 b14 b16

theorem d11433 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 19 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u8x0 (d11431 v h) b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b31 : v 31 := u8x0 (d11429 v h) b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u8x0 (d11420 v h) b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b74 : v 74 := u7x0 (d11416 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b39 : ¬ v 39 := u7x0 (d11412 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11414 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b196 : ¬ v 196 := u6x0 (d11415 v h) b19 b113 b39 b35 b73
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b84 : ¬ v 84 := u5x4 h.g16.c1949 b35 b73 b38 b39
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b30 : ¬ v 30 := u11x0 (d11432 v h) (neg2 b115) (neg2 b40) b38 (neg2 b31) (neg2 b106) (neg2 b59) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b75 : v 75 := u5x3 h.g14.c1700 b27 b73 b30 b32
  have b79 : ¬ v 79 := u5x3 h.g15.c1703 b27 b73 b30 b32
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u5x5 h.g44.c6235 b24 b127 b163 b199 b235

theorem d11434 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 38 ∨ ¬ v 17 ∨ ¬ v 74 ∨ v 27 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b75 : v 75 := u5x3 h.g14.c1700 b27 b73 b30 b32
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b15 : v 15 := u4x3 (d10805 v h) b24 (neg2 b74) (neg2 b75)
  have b11 : ¬ v 11 := u4x0 h.g1.c111 (neg2 b15) (neg2 b38) (neg2 b40)
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d11435 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 197 ∨ v 233 ∨ v 161 ∨ v 23 ∨ v 232 ∨ v 160 ∨ v 196 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 39 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u5x5 h.g43.c5964 b23 b39 b163 b199 b235

theorem d11436 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 40 ∨ v 23 ∨ ¬ v 17 ∨ v 78 ∨ v 232 ∨ v 160 ∨ v 196 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 39 ∨ v 27 ∨ v 35 ∨ ¬ v 76 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b77 : ¬ v 77 := u13x0 (d11435 v h) b197 b233 b161 b23 b232 b160 b196 b198 b234 b162 b39 b27
  have b36 : v 36 := u5x0 h.g16.c2010 b77 b78 (neg2 b83) b40
  have b20 : v 20 := u5x0 h.g13.c1443 b77 b78 b23 (neg2 b76)
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d11437 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 84 ∨ v 23 ∨ ¬ v 17 ∨ v 78 ∨ v 39 ∨ ¬ v 76 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u5x0 h.g16.c2012 b77 b78 b39 (neg2 b84)
  have b20 : v 20 := u5x0 h.g13.c1443 b77 b78 b23 (neg2 b76)
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d11438 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 77 ∨ v 23 ∨ v 232 ∨ v 160 ∨ v 196 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 19 ∨ v 39 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  exact u13x13 (d11435 v h) (neg2 b77) b197 b233 b161 b23 b232 b160 b196 b198 b234 b162 b39 b27

theorem d11439 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : v 74 := u7x0 (d11416 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11414 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b39 : ¬ v 39 := u7x0 (d11412 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b196 : ¬ v 196 := u6x0 (d11415 v h) b19 b113 b39 b35 b73
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b107 : ¬ v 107 := u8x0 (d11420 v h) b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b31 : v 31 := u8x0 (d11429 v h) b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b17 : v 17 := u8x0 (d11431 v h) b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b38 : v 38 := u8x0 (d11433 v h) b19 (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b40 : ¬ v 40 := u8x0 (d11434 v h) (neg2 b38) (neg2 b17) (neg2 b74) b27 b73 (neg2 b25) (neg2 b33)
  have b83 : ¬ v 83 := u16x0 (d11436 v h) b40 b23 (neg2 b17) b78 b232 b160 b196 b198 b234 b162 b39 b27 b35 (neg2 b76) (neg2 b33)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b77 : v 77 := u8x0 (d11437 v h) (neg2 b84) b23 (neg2 b17) b78 b39 (neg2 b76) (neg2 b33)
  have b75 : ¬ v 75 := u12x0 (d11438 v h) (neg2 b77) b23 b232 b160 b196 b198 b234 b162 b19 b39 b27
  have b32 : v 32 := u5x4 h.g14.c1700 b27 b73 b30 b75
  have b3 : ¬ v 3 := u9x0 (d11428 v h) (neg2 b32) (neg2 b38) b75 (neg2 b59) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b18 : v 18 := u5x0 h.g12.c1371 b69 (neg2 b74) b23 (neg2 b76)
  exact u9x9 (d11139 v h) (neg2 b57) b72 (neg2 b17) (neg2 b18) b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)

theorem d11440 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b1 : ¬ v 1 := u7x0 (d11414 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b74 : v 74 := u7x0 (d11416 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b19 : v 19 := u7x0 (d11439 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b39 : ¬ v 39 := u7x0 (d11412 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b38 : ¬ v 38 := u13x0 (d11430 v h) (neg2 b21) b75 (neg2 b115) b63 (neg2 b106) (neg2 b74) b39 (neg2 b59) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b30 : ¬ v 30 := u11x0 (d11432 v h) (neg2 b115) (neg2 b40) b38 (neg2 b31) (neg2 b106) (neg2 b59) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  exact u5x5 h.g14.c1700 b27 b73 b30 b75 b32

theorem d11441 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b39 : ¬ v 39 := u7x0 (d11412 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11414 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b74 : v 74 := u7x0 (d11416 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b19 : v 19 := u7x0 (d11439 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b31 : ¬ v 31 := u7x0 (d11440 v h) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u11x0 (d11427 v h) b75 (neg2 b115) b31 (neg2 b106) (neg2 b59) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : v 63 := u13x4 (d11430 v h) (neg2 b38) (neg2 b21) b75 (neg2 b115) (neg2 b106) (neg2 b74) b39 (neg2 b59) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g5.c493 (neg2 b19) (neg2 b59) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c185 (neg2 b5) (neg2 b59) (neg2 b63)
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d11442 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 27 ∨ v 32 ∨ v 30 ∨ ¬ v 74 ∨ v 31 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b26 : v 26 := u5x0 h.g14.c1679 b29 b30 b31 b32
  have b18 : ¬ v 18 := u4x0 h.g4.c372 (neg2 b19) (neg2 b26) (neg2 b27)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b102 : ¬ v 102 := u3x0 h.g22.c3104 (neg2 b74) b18
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  exact u2x2 (d7933 v h) b101 b102

theorem d11443 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 64 ∨ ¬ v 38 ∨ v 75 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  exact u5x5 h.g10.c1131 b6 b73 b12 b75 b16

theorem d11444 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 115 ∨ v 3 ∨ ¬ v 27 ∨ v 30 ∨ ¬ v 74 ∨ v 31 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b18 : v 18 := u5x0 h.g12.c1365 b69 (neg2 b74) b71 (neg2 b76)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b26 : v 26 := u8x0 (d11049 v h) b31 b30 (neg2 b5) b3 (neg2 b27) (neg2 b25) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b50 : v 50 := u5x3 h.g35.c4437 b2 b34 (neg2 b158) b58
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d11445 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 27 ∨ v 234 ∨ v 30 ∨ v 232 ∨ ¬ v 74 ∨ v 31 ∨ v 59 ∨ v 35 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b18 : v 18 := u5x0 h.g12.c1365 b69 (neg2 b74) b71 (neg2 b76)
  have b5 : ¬ v 5 := u11x0 (d11444 v h) (neg2 b115) b3 (neg2 b27) b30 (neg2 b74) b31 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b199 : ¬ v 199 := u5x3 h.g36.c4669 b5 b35 b153 b59
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b163 : v 163 := u5x2 h.g33.c4203 b17 b127 b199 b235
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d11446 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 75 ∨ ¬ v 74 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b64 : v 64 := u5x4 h.g21.c2919 b59 b73 b62 b75
  have b96 : ¬ v 96 := u5x4 h.g21.c2918 b59 b73 b62 b75
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b27 : v 27 := u5x0 h.g15.c1706 b73 b30 b31 b32
  have b3 : ¬ v 3 := u9x0 (d11443 v h) (neg2 b27) (neg2 b64) (neg2 b38) b75 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b26 : v 26 := u5x0 h.g14.c1625 b69 b30 b31 b32
  have b115 : ¬ v 115 := u15x0 (d11445 v h) (neg2 b26) b3 (neg2 b27) b234 b30 b232 (neg2 b74) b31 b59 b35 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b266 : v 266 := u11x0 (d11015 v h) (neg2 b18) b115 b3 b69 (neg2 b57) (neg2 b27) b30 b31 (neg2 b25) (neg2 b33)
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b113 : v 113 := u5x4 (d10984 v h) b17 (neg2 b74) b115 (neg2 b76)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  exact u5x5 h.g36.c4678 b5 b35 (neg2 b163) (neg2 b199) b59

theorem d11447 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 27 ∨ v 30 ∨ v 116 ∨ v 32 ∨ v 38 ∨ v 232 ∨ v 114 ∨ ¬ v 74 ∨ v 31 ∨ v 59 ∨ v 35 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u5x0 h.g14.c1625 b69 b30 b31 b32
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b115 : ¬ v 115 := u15x0 (d11445 v h) (neg2 b26) b3 (neg2 b27) b234 b30 b232 (neg2 b74) b31 b59 b35 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b266 : v 266 := u11x0 (d11015 v h) (neg2 b18) b115 b3 b69 (neg2 b57) (neg2 b27) b30 b31 (neg2 b25) (neg2 b33)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b199 : ¬ v 199 := u13x0 (d11016 v h) (neg2 b163) b115 (neg2 b74) b3 b69 b59 b38 b35 (neg2 b27) b30 b31 (neg2 b25)
  exact u2x2 (d10596 v h) b199 (neg2 b1)

theorem d11448 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 74 ∨ v 39 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b38 : ¬ v 38 := u9x0 (d11446 v h) b75 (neg2 b74) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b84 : ¬ v 84 := u5x4 h.g16.c1949 b35 b73 b38 b39
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b62 : v 62 := u5x2 h.g21.c2919 b59 b73 b75 b64
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b27 : v 27 := u5x0 h.g15.c1706 b73 b30 b31 b32
  have b3 : v 3 := u16x0 (d11447 v h) (neg2 b27) b30 b116 b32 b38 b232 b114 (neg2 b74) b31 b59 b35 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  exact u5x5 h.g10.c1131 b6 b73 b12 b75 b16

theorem d11449 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 71 ∨ ¬ v 14 ∨ ¬ v 62 ∨ v 232 ∨ ¬ v 3 ∨ ¬ v 27 ∨ v 84 ∨ ¬ v 75 ∨ v 114 ∨ ¬ v 74 ∨ v 39 ∨ v 35 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b118 : ¬ v 118 := u3x0 (d10758 v h) (neg2 b101) (neg2 b3)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b22 : ¬ v 22 := u4x1 h.g5.c481 (neg2 b17) (neg2 b57) (neg2 b62)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u16x0 (d11077 v h) (neg2 b83) b121 b118 b70 b160 b161 b22 (neg2 b17) b119 (neg2 b75) b71 b159 b6 (neg2 b25) (neg2 b33)
  exact u5x5 h.g43.c5964 b23 b39 b163 b199 b235

theorem d11450 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 232 ∨ ¬ v 3 ∨ ¬ v 27 ∨ v 38 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 39 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b84 : ¬ v 84 := u5x4 h.g16.c1949 b35 b73 b38 b39
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b14 : v 14 := u5x3 h.g10.c1137 b6 b73 b12 b16
  have b71 : ¬ v 71 := u5x3 h.g10.c1134 b6 b73 b12 b16
  have b106 : ¬ v 106 := u17x0 (d11449 v h) b71 (neg2 b14) (neg2 b62) b232 (neg2 b3) (neg2 b27) b84 (neg2 b75) b114 (neg2 b74) b39 b35 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  exact u5x5 h.g9.c893 b5 b73 b11 b13 b15

theorem d11451 (v : Nat → Prop) (h : Inputs v) : v 232 ∨ ¬ v 3 ∨ ¬ v 27 ∨ v 38 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 39 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b232 : ¬ v 232 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b84 : ¬ v 84 := u5x4 h.g16.c1949 b35 b73 b38 b39
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b62 : ¬ v 62 := u13x0 (d11450 v h) b232 (neg2 b3) (neg2 b27) b38 (neg2 b75) (neg2 b74) b39 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b95 : ¬ v 95 := u5x3 h.g21.c2922 b59 b73 b62 b64
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b70 : ¬ v 70 := u5x2 h.g10.c1128 b6 b73 b14 b16
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b23 : ¬ v 23 := u4x1 h.g5.c482 (neg2 b17) (neg2 b57) (neg2 b63)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u5x5 h.g43.c5964 b23 b39 b163 b199 b235

theorem d11452 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 30 ∨ ¬ v 27 ∨ v 32 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 31 ∨ v 35 ∨ ¬ v 76 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u4x0 h.g4.c366 (neg2 b19) (neg2 b25) (neg2 b27)
  have b21 : ¬ v 21 := u8x1 (d11442 v h) (neg2 b19) (neg2 b27) b32 b30 (neg2 b74) b31 b35
  exact u5x5 h.g12.c1341 b17 b21 (neg2 b74) (neg2 b75) (neg2 b76)

theorem d11453 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 27 ∨ v 38 ∨ ¬ v 74 ∨ v 39 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : ¬ v 84 := u5x4 h.g16.c1949 b35 b73 b38 b39
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b75 : v 75 := u9x0 (d11448 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b19 : ¬ v 19 := u10x0 (d11452 v h) b30 (neg2 b27) b32 (neg2 b75) (neg2 b74) b31 b35 (neg2 b76) (neg2 b25)
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b3 : v 3 := u16x0 (d11447 v h) (neg2 b27) b30 b116 b32 b38 b232 b114 (neg2 b74) b31 b59 b35 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  exact u12x12 (d11451 v h) b232 (neg2 b3) (neg2 b27) b38 (neg2 b75) (neg2 b74) b39 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)

theorem d11454 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ v 197 ∨ v 196 ∨ v 198 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b195 : ¬ v 195 := u3x0 h.g28.c3728 (neg2 b81) b35
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d11455 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 18 ∨ v 3 ∨ v 62 ∨ v 64 ∨ ¬ v 75 ∨ ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  exact u5x5 h.g20.c2838 b58 b69 b62 b71 b64

theorem d11456 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 62 ∨ ¬ v 27 ∨ v 116 ∨ v 64 ∨ ¬ v 75 ∨ v 114 ∨ ¬ v 74 ∨ v 59 ∨ v 35 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b18 : v 18 := u5x0 h.g12.c1368 b69 (neg2 b74) (neg2 b75) (neg2 b76)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b115 : ¬ v 115 := u7x0 (d11455 v h) (neg2 b18) b3 b62 b64 (neg2 b75) (neg2 b57)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  exact u5x5 h.g36.c4669 b5 b35 b153 (neg2 b199) b59

theorem d11457 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 38 ∨ ¬ v 74 ∨ v 39 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b84 : ¬ v 84 := u5x4 h.g16.c1949 b35 b73 b38 b39
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b75 : v 75 := u9x0 (d11448 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b30 : v 30 := u11x0 (d11453 v h) (neg2 b27) b38 (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b3 : v 3 := u13x0 (d11456 v h) b62 (neg2 b27) b116 b64 (neg2 b75) b114 (neg2 b74) b59 b35 (neg2 b57) (neg2 b76) (neg2 b25)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  exact u5x5 h.g10.c1137 b6 b73 b12 b14 b16

theorem d11458 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 3 ∨ ¬ v 63 ∨ ¬ v 30 ∨ ¬ v 40 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b6 : v 6 := u5x0 h.g10.c1137 b73 b12 b14 b16
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  exact u5x5 h.g9.c893 b5 b73 b11 b13 b15

theorem d11459 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 78 ∨ ¬ v 30 ∨ v 27 ∨ v 116 ∨ ¬ v 40 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 39 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b95 : ¬ v 95 := u5x3 h.g21.c2922 b59 b73 b62 b64
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b6 : v 6 := u5x0 h.g10.c1137 b73 b12 b14 b16
  have b1 : ¬ v 1 := u9x0 (d11458 v h) (neg2 b3) (neg2 b63) (neg2 b30) (neg2 b40) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b23 : ¬ v 23 := u4x1 h.g5.c482 (neg2 b17) (neg2 b57) (neg2 b63)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b77 : ¬ v 77 := u13x0 (d11435 v h) b197 b233 b161 b23 b232 b160 b196 b198 b234 b162 b39 b27
  have b20 : v 20 := u5x0 h.g13.c1443 b77 b78 b23 (neg2 b76)
  have b8 : v 8 := u5x0 h.g11.c1200 b77 b78 b14 b16
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d11460 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 74 ∨ v 39 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u9x0 (d11448 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b84 : ¬ v 84 := u5x4 h.g16.c1949 b35 b73 b38 b39
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b27 : ¬ v 27 := u10x0 (d11457 v h) b38 (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b78 : ¬ v 78 := u5x2 h.g14.c1697 b27 b73 b31 b32
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b3 : ¬ v 3 := u14x0 (d11459 v h) b78 (neg2 b30) b27 b116 (neg2 b40) (neg2 b75) (neg2 b74) b39 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b18 : v 18 := u5x0 h.g12.c1368 b69 (neg2 b74) (neg2 b75) (neg2 b76)
  have b115 : ¬ v 115 := u7x0 (d11455 v h) (neg2 b18) b3 b62 b64 (neg2 b75) (neg2 b57)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  exact u4x4 (d7870 v h) b11 b13 b15 b2

theorem d11461 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 63 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  exact u4x4 (d7870 v h) b11 b13 b15 b2

theorem d11462 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 113 ∨ v 64 ∨ v 62 ∨ v 30 ∨ ¬ v 75 ∨ v 114 ∨ ¬ v 74 ∨ v 31 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b18 : v 18 := u5x0 h.g12.c1368 b69 (neg2 b74) (neg2 b75) (neg2 b76)
  have b115 : ¬ v 115 := u7x0 (d11455 v h) (neg2 b18) b3 b62 b64 (neg2 b75) (neg2 b57)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b17 : v 17 := u5x0 (d10984 v h) (neg2 b74) b115 (neg2 b76) b113
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  exact u5x5 h.g14.c1623 b26 b69 b30 b31 b72

theorem d11463 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 6 ∨ v 16 ∨ v 12 ∨ ¬ v 3 ∨ ¬ v 63 ∨ v 27 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 39 ∨ v 35 ∨ ¬ v 57 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b23 : ¬ v 23 := u4x1 h.g5.c482 (neg2 b17) (neg2 b57) (neg2 b63)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b77 : ¬ v 77 := u12x1 (d11438 v h) (neg2 b75) b23 b232 b160 b196 b198 b234 b162 b19 b39 b27
  have b20 : v 20 := u5x0 h.g13.c1452 b77 (neg2 b74) b23 (neg2 b76)
  have b8 : v 8 := u5x0 h.g11.c1218 b77 b12 b14 b16
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d11464 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 74 ∨ v 39 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b38 : v 38 := u9x0 (d11460 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b75 : v 75 := u9x0 (d11448 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b64 : ¬ v 64 := u4x3 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57)
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b1 : ¬ v 1 := u7x0 (d11461 v h) (neg2 b63) (neg2 b32) (neg2 b38) (neg2 b57) (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b3 : v 3 := u12x0 (d11462 v h) b113 b64 b62 b30 (neg2 b75) b114 (neg2 b74) b31 (neg2 b57) (neg2 b76) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b6 : v 6 := u5x0 h.g10.c1137 b73 b12 b14 b16
  have b116 : ¬ v 116 := u13x0 (d11463 v h) (neg2 b6) b16 b12 (neg2 b3) (neg2 b63) b27 (neg2 b75) (neg2 b74) b39 b35 (neg2 b57) (neg2 b76)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b23 : ¬ v 23 := u4x1 h.g5.c482 (neg2 b17) (neg2 b57) (neg2 b63)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  exact u16x16 (d11436 v h) (neg2 b83) b40 b23 (neg2 b17) b78 b232 b160 b196 b198 b234 b162 b39 b27 b35 (neg2 b76) (neg2 b33)

theorem d11465 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 113 ∨ ¬ v 27 ∨ ¬ v 38 ∨ ¬ v 75 ∨ v 114 ∨ ¬ v 74 ∨ v 31 ∨ v 59 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b64 : ¬ v 64 := u4x3 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57)
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b3 : v 3 := u12x0 (d11462 v h) b113 b64 b62 b30 (neg2 b75) b114 (neg2 b74) b31 (neg2 b57) (neg2 b76) (neg2 b25)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  exact u5x5 h.g10.c1137 b6 b73 b12 b14 b16

theorem d11466 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 6 ∨ ¬ v 63 ∨ v 125 ∨ v 233 ∨ v 197 ∨ v 161 ∨ v 124 ∨ v 196 ∨ v 232 ∨ v 160 ∨ v 198 ∨ v 234 ∨ v 126 ∨ v 162 ∨ ¬ v 75 ∨ v 35 ∨ ¬ v 57 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b23 : ¬ v 23 := u4x1 h.g5.c482 (neg2 b17) (neg2 b57) (neg2 b63)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g43.c5910 b23 b127 b163 b199 b235

theorem d11467 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 23 ∨ ¬ v 84 ∨ v 6 ∨ v 233 ∨ v 197 ∨ v 161 ∨ v 196 ∨ v 232 ∨ v 160 ∨ v 39 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  exact u13x13 (d11062 v h) (neg2 b84) b195 b232 b196 b160 b161 b233 b197 b23 b231 b39 b159 b35

theorem d11468 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 32 ∨ v 113 ∨ ¬ v 27 ∨ v 62 ∨ v 30 ∨ ¬ v 75 ∨ v 114 ∨ ¬ v 74 ∨ v 39 ∨ v 31 ∨ v 59 ∨ v 35 ∨ ¬ v 57 ∨ ¬ v 76 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b19 : ¬ v 19 := u10x0 (d11452 v h) b30 (neg2 b27) b32 (neg2 b75) (neg2 b74) b31 b35 (neg2 b76) (neg2 b25)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b3 : v 3 := u12x0 (d11462 v h) b113 b64 b62 b30 (neg2 b75) b114 (neg2 b74) b31 (neg2 b57) (neg2 b76) (neg2 b25)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b115 : ¬ v 115 := u19x0 (d11466 v h) b6 (neg2 b63) b125 b233 b197 b161 b124 b196 b232 b160 b198 b234 b126 b162 (neg2 b75) b35 (neg2 b57) b105
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b17 : v 17 := u5x0 (d10984 v h) (neg2 b74) b115 (neg2 b76) b113
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b23 : ¬ v 23 := u4x1 h.g5.c482 (neg2 b17) (neg2 b57) (neg2 b63)
  have b69 : ¬ v 69 := u12x0 (d11467 v h) b23 (neg2 b84) b6 b233 b197 b161 b196 b232 b160 b39 b35
  have b26 : v 26 := u5x0 h.g14.c1625 b69 b30 b31 b32
  have b18 : v 18 := u5x0 h.g12.c1368 b69 (neg2 b74) (neg2 b75) (neg2 b76)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d11469 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 14 ∨ v 6 ∨ ¬ v 3 ∨ v 233 ∨ v 197 ∨ v 161 ∨ v 196 ∨ v 232 ∨ v 160 ∨ v 32 ∨ v 30 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 39 ∨ v 31 ∨ v 35 ∨ ¬ v 76 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b69 : ¬ v 69 := u12x0 (d11467 v h) b23 (neg2 b84) b6 b233 b197 b161 b196 b232 b160 b39 b35
  have b26 : v 26 := u5x0 h.g14.c1625 b69 b30 b31 b32
  have b18 : v 18 := u5x0 h.g12.c1368 b69 (neg2 b74) (neg2 b75) (neg2 b76)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d11470 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 113 ∨ ¬ v 74 ∨ v 39 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b75 : v 75 := u9x0 (d11448 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u9x0 (d11460 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b27 : v 27 := u9x0 (d11464 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b32 : ¬ v 32 := u13x0 (d11465 v h) b113 (neg2 b27) (neg2 b38) (neg2 b75) b114 (neg2 b74) b31 b59 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b64 : v 64 := u17x0 (d11468 v h) b32 b113 (neg2 b27) b62 b30 (neg2 b75) b114 (neg2 b74) b39 b31 b59 b35 (neg2 b57) (neg2 b76) b73 (neg2 b25)
  have b40 : ¬ v 40 := u4x1 h.g8.c679 (neg2 b33) (neg2 b57) (neg2 b64)
  have b82 : ¬ v 82 := u5x2 h.g16.c1941 b35 b73 b39 b40
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b19 : ¬ v 19 := u10x0 (d11452 v h) b30 (neg2 b27) b32 (neg2 b75) (neg2 b74) b31 b35 (neg2 b76) (neg2 b25)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b14 : v 14 := u5x3 h.g10.c1137 b6 b73 b12 b16
  have b71 : ¬ v 71 := u5x3 h.g10.c1134 b6 b73 b12 b16
  have b116 : ¬ v 116 := u19x0 (d11469 v h) (neg2 b14) b6 (neg2 b3) b233 b197 b161 b196 b232 b160 b32 b30 (neg2 b75) (neg2 b74) b39 b31 b35 (neg2 b76) (neg2 b25)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  exact u17x17 (d11079 v h) (neg2 b17) b113 b124 b119 b114 (neg2 b74) b231 (neg2 b75) (neg2 b14) b71 (neg2 b38) b159 (neg2 b3) (neg2 b27) b105 (neg2 b25) (neg2 b33)

theorem d11471 (v : Nat → Prop) (h : Inputs v) : v 113 ∨ ¬ v 74 ∨ v 39 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : ¬ v 113 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : v 27 := u9x0 (d11464 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u9x0 (d11460 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b75 : v 75 := u9x0 (d11448 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b32 : ¬ v 32 := u13x0 (d11465 v h) b113 (neg2 b27) (neg2 b38) (neg2 b75) b114 (neg2 b74) b31 b59 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b19 : ¬ v 19 := u10x0 (d11452 v h) b30 (neg2 b27) b32 (neg2 b75) (neg2 b74) b31 b35 (neg2 b76) (neg2 b25)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b3 : ¬ v 3 := u10x0 (d11470 v h) b113 (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : v 26 := u5x0 h.g14.c1625 b69 b30 b31 b32
  have b18 : v 18 := u5x0 h.g12.c1368 b69 (neg2 b74) (neg2 b75) (neg2 b76)
  have b115 : ¬ v 115 := u15x0 (d11445 v h) (neg2 b26) b3 (neg2 b27) b234 b30 b232 (neg2 b74) b31 b59 b35 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  exact u5x5 (d10984 v h) b17 (neg2 b74) b115 (neg2 b76) b113

theorem d11472 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 39 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b75 : v 75 := u9x0 (d11448 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : v 27 := u9x0 (d11464 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : v 113 := u9x0 (d11471 v h) (neg2 b74) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b195 : ¬ v 195 := u3x0 h.g28.c3728 (neg2 b81) b35
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d11473 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 63 ∨ ¬ v 27 ∨ ¬ v 40 ∨ v 74 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  exact u5x5 h.g9.c875 b5 b73 b74 b13 b15

theorem d11474 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u8x0 (d11472 v h) b39 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b40 : v 40 := u5x4 h.g16.c1932 b35 b73 b74 b39
  have b84 : ¬ v 84 := u5x4 h.g16.c1931 b35 b73 b74 b39
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b27 : v 27 := u5x0 h.g14.c1688 b73 b74 b31 b32
  have b63 : v 63 := u5x3 h.g21.c2907 b59 b73 b74 b64
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b1 : ¬ v 1 := u9x0 (d11473 v h) (neg2 b63) (neg2 b27) (neg2 b40) b74 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b3 : v 3 := u3x2 h.g23.c3203 (neg2 b114) (neg2 b70)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  exact u5x5 h.g10.c1119 b6 b73 b74 b14 b16

theorem d11475 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 64 ∨ v 74 ∨ ¬ v 39 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  exact u5x5 h.g10.c1119 b6 b73 b74 b14 b16

theorem d11476 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 3 ∨ ¬ v 75 ∨ v 63 ∨ v 31 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b30 : ¬ v 30 := u8x0 (d11401 v h) (neg2 b75) b72 (neg2 b17) b69 b63 (neg2 b57) (neg2 b25)
  have b26 : v 26 := u5x0 h.g14.c1623 b69 b30 b31 b72
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b62 : v 62 := u5x2 h.g20.c2842 b58 b69 b63 b72
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  exact u4x4 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57) (neg2 b62)

theorem d11477 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : v 39 := u7x0 (d11474 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b64 : v 64 := u5x4 h.g21.c2907 b59 b73 b74 b63
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b27 : v 27 := u5x0 h.g14.c1688 b73 b74 b31 b32
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b3 : ¬ v 3 := u9x0 (d11475 v h) (neg2 b27) (neg2 b64) b74 (neg2 b39) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b116 : ¬ v 116 := u8x0 (d11476 v h) b3 (neg2 b75) b63 b31 (neg2 b57) (neg2 b76) (neg2 b25)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  exact u5x5 h.g36.c4669 b5 b35 b153 (neg2 b199) b59

theorem d11478 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 153 ∨ ¬ v 27 ∨ v 59 ∨ v 35 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  exact u5x5 h.g36.c4669 b5 b35 b153 (neg2 b199) b59

theorem d11479 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 40 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : v 74 := u7x0 (d11477 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u9x0 (d11446 v h) b75 (neg2 b74) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  exact u5x5 h.g16.c1944 b35 b73 b38 b75 b40

theorem d11480 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 64 ∨ ¬ v 27 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b40 : ¬ v 40 := u4x1 h.g8.c679 (neg2 b33) (neg2 b57) (neg2 b64)
  have b75 : v 75 := u8x0 (d11479 v h) b40 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : v 74 := u7x0 (d11477 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b39 : v 39 := u7x0 (d11474 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b1 : ¬ v 1 := u6x0 (d11478 v h) b153 (neg2 b27) b59 b35 (neg2 b25)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : ¬ v 116 := u8x0 (d11476 v h) b3 (neg2 b75) b63 b31 (neg2 b57) (neg2 b76) (neg2 b25)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b38 : v 38 := u5x2 h.g16.c1947 b35 b73 (neg2 b83) b40
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  exact u5x5 h.g14.c1625 b26 b69 b30 b31 b32

theorem d11481 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 27 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : v 74 := u7x0 (d11477 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u7x0 (d11474 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b40 : ¬ v 40 := u4x1 h.g8.c679 (neg2 b33) (neg2 b57) (neg2 b64)
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  have b75 : v 75 := u8x0 (d11479 v h) b40 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b3 : v 3 := u9x0 (d11480 v h) (neg2 b64) (neg2 b27) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b12 : v 12 := u5x2 h.g10.c1137 b6 b73 b14 b16
  have b70 : ¬ v 70 := u5x2 h.g10.c1128 b6 b73 b14 b16
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b83 : ¬ v 83 := u5x3 h.g16.c1947 b35 b73 b38 b40
  have b19 : ¬ v 19 := u10x0 (d11452 v h) b30 (neg2 b27) b32 (neg2 b75) (neg2 b74) b31 b35 (neg2 b76) (neg2 b25)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b17 : v 17 := u5x0 (d10984 v h) (neg2 b74) b115 (neg2 b76) b113
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g42.c5587 b22 b127 b163 b199 b62

theorem d11482 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 210 ∨ v 174 ∨ v 246 ∨ v 139 ∨ ¬ v 84 ∨ v 12 ∨ v 138 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b137 : ¬ v 137 := u3x0 h.g24.c3352 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b173 : ¬ v 173 := u3x0 h.g27.c3584 (neg2 b69) b12
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  exact u9x9 (d11333 v h) (neg2 b84) b140 b173 b174 b246 b245 b38 b210 b209

theorem d11483 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 83 ∨ ¬ v 75 ∨ ¬ v 27 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u7x0 (d11474 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b64 : ¬ v 64 := u8x0 (d11481 v h) (neg2 b27) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b62 : v 62 := u5x2 h.g21.c2925 b59 b73 b63 b64
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : v 74 := u7x0 (d11477 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b16 : v 16 := u5x4 h.g10.c1137 b6 b73 b12 b14
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b19 : ¬ v 19 := u10x0 (d11452 v h) b30 (neg2 b27) b32 (neg2 b75) (neg2 b74) b31 b35 (neg2 b76) (neg2 b25)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b113 : ¬ v 113 := u5x0 (d11454 v h) b197 b196 b198 b35
  have b17 : v 17 := u5x0 (d10984 v h) (neg2 b74) b115 (neg2 b76) b113
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b22 : ¬ v 22 := u4x1 h.g5.c481 (neg2 b17) (neg2 b57) (neg2 b62)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b69 : ¬ v 69 := u9x0 (d11482 v h) b210 b174 b246 b139 (neg2 b84) b12 b138 b38
  have b18 : v 18 := u5x0 h.g12.c1368 b69 (neg2 b74) (neg2 b75) (neg2 b76)
  have b26 : v 26 := u5x0 h.g14.c1625 b69 b30 b31 b32
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d11484 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 75 ∨ ¬ v 27 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : v 74 := u7x0 (d11477 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b39 : v 39 := u7x0 (d11474 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b3 : ¬ v 3 := u10x0 (d11483 v h) b83 (neg2 b75) (neg2 b27) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b116 : ¬ v 116 := u8x0 (d11476 v h) b3 (neg2 b75) b63 b31 (neg2 b57) (neg2 b76) (neg2 b25)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  exact u6x6 (d11478 v h) (neg2 b1) b153 (neg2 b27) b59 b35 (neg2 b25)

theorem d11485 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 27 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : v 39 := u7x0 (d11474 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b64 : ¬ v 64 := u8x0 (d11481 v h) (neg2 b27) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b94 : ¬ v 94 := u5x2 h.g21.c2916 b59 b73 b63 b64
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b62 : v 62 := u5x2 h.g21.c2925 b59 b73 b63 b64
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : v 74 := u7x0 (d11477 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b40 : v 40 := u5x4 h.g16.c1947 b35 b73 b38 (neg2 b83)
  have b84 : ¬ v 84 := u5x4 h.g16.c1946 b35 b73 b38 (neg2 b83)
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b3 : v 3 := u16x0 (d11447 v h) (neg2 b27) b30 b116 b32 b38 b232 b114 (neg2 b74) b31 b59 b35 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  exact u5x5 h.g10.c1137 b6 b73 b12 b14 b16

theorem d11486 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : v 74 := u7x0 (d11477 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b39 : v 39 := u7x0 (d11474 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b64 : ¬ v 64 := u8x0 (d11481 v h) (neg2 b27) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b62 : v 62 := u5x2 h.g21.c2925 b59 b73 b63 b64
  have b94 : ¬ v 94 := u5x2 h.g21.c2916 b59 b73 b63 b64
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b83 : ¬ v 83 := u8x0 (d11485 v h) (neg2 b27) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b75 : ¬ v 75 := u9x1 (d11484 v h) b83 (neg2 b27) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : v 40 := u5x4 h.g16.c1944 b35 b73 b38 b75
  have b84 : ¬ v 84 := u5x4 h.g16.c1943 b35 b73 b38 b75
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b3 : v 3 := u16x0 (d11447 v h) (neg2 b27) b30 b116 b32 b38 b232 b114 (neg2 b74) b31 b59 b35 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  exact u5x5 h.g10.c1131 b6 b73 b12 b75 b16

theorem d11487 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 27 ∨ v 63 ∨ v 31 ∨ v 59 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b62 : v 62 := u5x2 h.g21.c2925 b59 b73 b63 b64
  exact u4x4 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57) (neg2 b62)

theorem d11488 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 3 ∨ ¬ v 32 ∨ ¬ v 62 ∨ ¬ v 39 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b6 : v 6 := u5x0 h.g10.c1137 b73 b12 b14 b16
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  exact u5x5 h.g9.c893 b5 b73 b11 b13 b15

theorem d11489 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 233 ∨ v 197 ∨ v 161 ∨ v 196 ∨ v 160 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 22 ∨ v 232 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d11490 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 161 ∨ v 160 ∨ v 162 ∨ v 24 ∨ v 64 ∨ ¬ v 32 ∨ v 40 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b163 : v 163 := u5x2 h.g44.c6291 b24 b40 b199 b64
  have b48 : v 48 := u5x2 h.g44.c6309 b24 b40 b199 b64
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  have b41 : ¬ v 41 := u4x2 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b48)
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  exact u2x2 (d7929 v h) (neg2 b85) b41

theorem d11491 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 62 ∨ v 115 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : ¬ v 27 := u7x0 (d11486 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b64 : ¬ v 64 := u4x3 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u7x0 (d11474 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b40 : ¬ v 40 := u9x0 (d11487 v h) b27 b63 b31 b59 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b75 : v 75 := u8x0 (d11479 v h) b40 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b74 : v 74 := u7x0 (d11477 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b6 : v 6 := u5x0 h.g10.c1137 b73 b12 b14 b16
  have b1 : ¬ v 1 := u9x0 (d11488 v h) (neg2 b3) (neg2 b32) (neg2 b62) (neg2 b39) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : v 17 := u5x0 (d10984 v h) (neg2 b74) b115 (neg2 b76) b113
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b199 : v 199 := u9x0 (d11490 v h) b161 b160 b162 b24 b64 (neg2 b32) b40 (neg2 b25)
  have b163 : ¬ v 163 := u5x2 h.g38.c4840 b27 b35 (neg2 b199) b59
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b56 : v 56 := u5x3 h.g44.c6297 b24 b40 b163 b64
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b49 : ¬ v 49 := u4x2 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b56)
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d11492 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 115 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u7x0 (d11474 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b27 : ¬ v 27 := u7x0 (d11486 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : ¬ v 40 := u9x0 (d11487 v h) b27 b63 b31 b59 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b75 : v 75 := u8x0 (d11479 v h) b40 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : v 74 := u7x0 (d11477 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b3 : ¬ v 3 := u9x0 (d11491 v h) (neg2 b62) b115 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u8x0 (d11476 v h) b3 (neg2 b75) b63 b31 (neg2 b57) (neg2 b76) (neg2 b25)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  exact u4x4 (d7870 v h) b11 b13 b15 b2

theorem d11493 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 30 ∨ ¬ v 64 ∨ ¬ v 39 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  exact u4x4 (d7870 v h) b11 b13 b15 b2

theorem d11494 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 210 ∨ v 174 ∨ v 246 ∨ ¬ v 84 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  exact u9x9 (d11333 v h) (neg2 b84) b140 b173 b174 b246 b245 b38 b210 b209

theorem d11495 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 156 ∨ v 155 ∨ v 157 ∨ v 34 ∨ v 12 ∨ v 139 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b261 : ¬ v 261 := u3x0 h.g45.c6435 (neg2 b140) b12
  have b137 : v 137 := u4x1 h.g24.c3374 (neg2 b140) b138 b139
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b81 : v 81 := u2x1 h.g24.c3350 (neg2 b137)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u3x0 h.g25.c3463 (neg2 b81) b34
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11496 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 197 ∨ v 196 ∨ v 255 ∨ v 254 ∨ ¬ v 84 ∨ v 22 ∨ v 62 ∨ v 38 ∨ v 59 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b373 : ¬ v 373 := u3x0 h.g55.c7363 (neg2 b176) b38
  have b199 : v 199 := u5x3 h.g42.c5650 b22 b38 (neg2 b176) b62
  exact u9x9 (d10888 v h) (neg2 b199) b373 b35 b196 b254 (neg2 b84) b197 b255 b59

theorem d11497 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 197 ∨ v 161 ∨ v 196 ∨ v 160 ∨ v 198 ∨ v 162 ∨ v 22 ∨ v 62 ∨ v 38 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b195 : ¬ v 195 := u3x0 h.g28.c3730 (neg2 b93) b59
  have b159 : ¬ v 159 := u3x0 h.g26.c3498 (neg2 b93) b59
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u5x5 h.g42.c5641 b22 b38 b163 b199 b62

theorem d11498 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u7x0 (d11474 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b27 : ¬ v 27 := u7x0 (d11486 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : ¬ v 40 := u9x0 (d11487 v h) b27 b63 b31 b59 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b75 : v 75 := u8x0 (d11479 v h) b40 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : v 74 := u7x0 (d11477 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b83 : ¬ v 83 := u5x3 h.g16.c1947 b35 b73 b38 b40
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b62 : ¬ v 62 := u8x0 (d11492 v h) b115 b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b96 : ¬ v 96 := u5x4 h.g21.c2924 b59 b73 b62 b63
  have b64 : v 64 := u5x4 h.g21.c2925 b59 b73 b62 b63
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b1 : ¬ v 1 := u7x0 (d11493 v h) (neg2 b30) (neg2 b64) (neg2 b39) (neg2 b57) (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : v 17 := u5x0 (d10984 v h) (neg2 b74) b115 (neg2 b76) b113
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b3 : v 3 := u8x1 (d11476 v h) (neg2 b116) (neg2 b75) b63 b31 (neg2 b57) (neg2 b76) (neg2 b25)
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b69 : ¬ v 69 := u9x0 (d11482 v h) b210 b174 b246 b139 (neg2 b84) b12 b138 b38
  have b6 : v 6 := u5x0 h.g10.c1137 b73 b12 b14 b16
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b18 : v 18 := u5x0 h.g12.c1368 b69 (neg2 b74) (neg2 b75) (neg2 b76)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b71 : v 71 := u5x3 h.g15.c1862 b34 b69 b38 (neg2 b84)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b140 : ¬ v 140 := u8x0 (d11495 v h) b156 b155 b157 b34 b12 b139 b138
  have b176 : ¬ v 176 := u11x0 (d11496 v h) b197 b196 b255 b254 (neg2 b84) b22 b62 b38 b59 b35
  have b93 : ¬ v 93 := u11x0 (d11497 v h) b197 b161 b196 b160 b198 b162 b22 b62 b38 b59
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b163 : v 163 := u11x2 (d11284 v h) b19 b22 b198 b234 b231 (neg2 b75) (neg2 b74) (neg2 b30) b38 (neg2 b25)
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b375 : ¬ v 375 := u2x0 h.g55.c7373 b256
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  exact u3x3 h.g55.c7371 (neg2 b374) (neg2 b212) b38

theorem d11499 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u7x0 (d11474 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b27 : ¬ v 27 := u7x0 (d11486 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u7x0 (d11498 v h) b31 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b64 : v 64 := u5x4 h.g21.c2925 b59 b73 b62 b63
  exact u4x4 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57) (neg2 b64)

theorem d11500 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 17 ∨ v 27 ∨ ¬ v 74 ∨ v 105 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d11501 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 248 ∨ v 138 ∨ v 210 ∨ v 174 ∨ v 175 ∨ v 211 ∨ v 139 ∨ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : ¬ v 173 := u3x0 h.g27.c3586 (neg2 b77) b30
  have b137 : ¬ v 137 := u3x0 h.g24.c3354 (neg2 b77) b30
  have b209 : ¬ v 209 := u3x0 h.g29.c3818 (neg2 b77) b30
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d11503 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 64 ∨ ¬ v 38 ∨ ¬ v 31 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  exact u4x4 (d7870 v h) b11 b13 b15 b2

theorem d11504 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 210 ∨ v 174 ∨ v 246 ∨ v 175 ∨ v 211 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d11505 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 75 ∨ v 113 ∨ ¬ v 74 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  exact u5x5 (d10984 v h) b17 (neg2 b74) b115 (neg2 b76) b113

theorem d11506 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 138 ∨ v 210 ∨ v 174 ∨ v 246 ∨ v 175 ∨ v 211 ∨ v 139 ∨ v 247 ∨ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b245 : ¬ v 245 := u3x0 h.g32.c4050 (neg2 b77) b30
  have b248 : v 248 := u9x1 (d11501 v h) (neg2 b77) b138 b210 b174 b175 b211 b139 b30
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d11507 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 78 ∨ v 23 ∨ ¬ v 17 ∨ ¬ v 74 ∨ v 40 ∨ v 39 ∨ ¬ v 76 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b20 : v 20 := u5x0 h.g13.c1452 b77 (neg2 b74) b23 (neg2 b76)
  have b36 : v 36 := u5x0 h.g16.c2013 b77 b78 b39 b40
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d11508 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 113 ∨ ¬ v 74 ∨ v 32 ∨ v 40 ∨ v 247 ∨ ¬ v 38 ∨ ¬ v 31 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b75 : v 75 := u5x3 h.g14.c1700 b27 b73 b30 b32
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b77 : v 77 := u9x0 (d11507 v h) b78 b23 (neg2 b17) (neg2 b74) b40 b39 (neg2 b76) (neg2 b33)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  exact u10x10 (d11506 v h) (neg2 b77) b138 b210 b174 b246 b175 b211 b139 b247 b30

theorem d11509 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 27 ∨ v 113 ∨ ¬ v 74 ∨ v 251 ∨ v 234 ∨ ¬ v 64 ∨ ¬ v 31 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b5 : ¬ v 5 := u4x0 h.g0.c73 (neg2 b13) (neg2 b27) (neg2 b31)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  exact u5x5 h.g44.c6235 b24 b127 b163 b199 b235

theorem d11510 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ v 3 ∨ v 113 ∨ v 114 ∨ v 32 ∨ ¬ v 38 ∨ ¬ v 31 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b72 : v 72 := u9x1 (d11139 v h) (neg2 b57) (neg2 b17) (neg2 b18) b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b71 : v 71 := u5x3 h.g14.c1619 b26 b69 b30 b32
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d11511 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : v 31 := u6x0 (d11499 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b96 : ¬ v 96 := u5x4 h.g21.c2924 b59 b73 b62 b63
  have b64 : v 64 := u5x4 h.g21.c2925 b59 b73 b62 b63
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b40 : ¬ v 40 := u4x1 h.g8.c679 (neg2 b33) (neg2 b57) (neg2 b64)
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  have b74 : v 74 := u5x2 h.g16.c1932 b35 b73 b39 b40
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b1 : ¬ v 1 := u7x0 (d11503 v h) (neg2 b64) (neg2 b38) (neg2 b31) (neg2 b57) (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b27 : v 27 := u11x0 (d11508 v h) b113 (neg2 b74) b32 b40 b247 (neg2 b38) (neg2 b31) b73 (neg2 b25) (neg2 b33)
  have b75 : ¬ v 75 := u11x0 (d11509 v h) (neg2 b27) b113 (neg2 b74) b251 b234 (neg2 b64) (neg2 b31) (neg2 b57) (neg2 b76) (neg2 b25)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b3 : ¬ v 3 := u9x0 (d11443 v h) (neg2 b27) (neg2 b64) (neg2 b38) b75 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b14 : ¬ v 14 := u4x1 h.g2.c241 (neg2 b6) (neg2 b27) (neg2 b31)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b17 : ¬ v 17 := u11x0 (d11510 v h) (neg2 b18) b3 b113 b114 b32 (neg2 b38) (neg2 b31) (neg2 b57) (neg2 b25) (neg2 b33)
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b26 : v 26 := u5x0 h.g14.c1619 b69 b30 b71 b32
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g4.c376 (neg2 b18) (neg2 b26) (neg2 b31)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b72 : v 72 := u5x4 h.g20.c2842 b58 b69 b62 b63
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  exact u4x4 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26) (neg2 b31)

theorem d11512 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 115 ∨ ¬ v 106 ∨ ¬ v 27 ∨ v 250 ∨ v 30 ∨ v 32 ∨ v 38 ∨ ¬ v 31 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b14 : ¬ v 14 := u4x1 h.g2.c241 (neg2 b6) (neg2 b27) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b72 : v 72 := u7x1 (d11222 v h) b71 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b26 : v 26 := u5x0 h.g14.c1619 b69 b30 b71 b32
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b2 : ¬ v 2 := u4x0 h.g0.c68 (neg2 b13) (neg2 b26) (neg2 b31)
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  exact u2x2 (d7946 v h) (neg2 b154) b2

theorem d11513 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 75 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : v 31 := u6x0 (d11499 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11511 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b62 : v 62 := u5x2 h.g21.c2925 b59 b73 b63 b64
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b27 : v 27 := u5x0 h.g14.c1700 b73 b30 b75 b32
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  exact u5x5 h.g10.c1131 b6 b73 b12 b75 b16

theorem d11514 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : v 31 := u6x0 (d11499 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11511 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b94 : ¬ v 94 := u5x2 h.g21.c2916 b59 b73 b63 b64
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b62 : v 62 := u5x2 h.g21.c2925 b59 b73 b63 b64
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : v 74 := u5x2 h.g21.c2907 b59 b73 b63 b64
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b84 : ¬ v 84 := u5x4 h.g16.c1949 b35 b73 b38 b39
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b27 : v 27 := u5x0 h.g14.c1700 b73 b30 b75 b32
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b3 : ¬ v 3 := u7x0 (d11513 v h) b75 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b1 : ¬ v 1 := u6x0 (d11478 v h) b153 (neg2 b27) b59 b35 (neg2 b25)
  have b115 : ¬ v 115 := u12x1 (d11512 v h) (neg2 b70) (neg2 b106) (neg2 b27) b250 b30 b32 b38 (neg2 b31) (neg2 b57) (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d11515 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u6x0 (d11514 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b31 : v 31 := u6x0 (d11499 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b38 : ¬ v 38 := u6x0 (d11511 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b94 : ¬ v 94 := u5x2 h.g21.c2916 b59 b73 b63 b64
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b62 : v 62 := u5x2 h.g21.c2925 b59 b73 b63 b64
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : v 74 := u5x2 h.g21.c2907 b59 b73 b63 b64
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b84 : ¬ v 84 := u5x4 h.g16.c1949 b35 b73 b38 b39
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b3 : ¬ v 3 := u12x1 (d11451 v h) b232 (neg2 b27) b38 (neg2 b75) (neg2 b74) b39 b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b1 : ¬ v 1 := u6x0 (d11478 v h) b153 (neg2 b27) b59 b35 (neg2 b25)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b106 : ¬ v 106 := u12x2 (d11512 v h) (neg2 b70) (neg2 b115) (neg2 b27) b250 b30 b32 b38 (neg2 b31) (neg2 b57) (neg2 b25) (neg2 b33)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d11517 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 62 ∨ ¬ v 40 ∨ ¬ v 31 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  exact u4x4 (d7870 v h) b11 b13 b15 b2

theorem d11518 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b59 : ¬ v 59 := u6x0 (d11441 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b31 : v 31 := u6x0 (d11499 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b38 : ¬ v 38 := u6x0 (d11511 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : v 40 := u5x4 h.g16.c1950 b35 b73 b38 b39
  have b84 : ¬ v 84 := u5x4 h.g16.c1949 b35 b73 b38 b39
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b74 : v 74 := u5x2 h.g21.c2907 b59 b73 b63 b64
  have b62 : v 62 := u5x2 h.g21.c2925 b59 b73 b63 b64
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b75 : v 75 := u6x0 (d11514 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u6x0 (d11515 v h) b35 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b79 : ¬ v 79 := u5x3 h.g15.c1703 b27 b73 b30 b32
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b1 : ¬ v 1 := u7x0 (d11517 v h) (neg2 b62) (neg2 b40) (neg2 b31) (neg2 b57) (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b22 : ¬ v 22 := u4x1 h.g5.c481 (neg2 b17) (neg2 b57) (neg2 b62)
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b246 : ¬ v 246 := u3x0 h.g32.c4059 (neg2 b83) b38
  have b210 : ¬ v 210 := u3x0 h.g29.c3827 (neg2 b83) b38
  have b174 : ¬ v 174 := u3x0 h.g27.c3595 (neg2 b83) b38
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b77 : ¬ v 77 := u10x0 (d11506 v h) b138 b210 b174 b246 b175 b211 b139 b247 b30
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  exact u2x2 h.g22.c3160 (neg2 b109) b77

theorem d11519 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 40 ∨ v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  have b75 : v 75 := u5x3 h.g14.c1700 b27 b73 b30 b32
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b74 : v 74 := u5x2 h.g21.c2907 b59 b73 b63 b64
  have b94 : ¬ v 94 := u5x2 h.g21.c2916 b59 b73 b63 b64
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b22 : ¬ v 22 := u4x1 h.g5.c481 (neg2 b17) (neg2 b57) (neg2 b62)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b15 : v 15 := u4x3 (d10805 v h) b24 (neg2 b74) (neg2 b75)
  have b5 : v 5 := u12x0 (d11489 v h) b233 b197 b161 b196 b160 b198 b234 b162 b22 b232 b38
  exact u4x4 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b35) (neg2 b40)

theorem d11520 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b62 : ¬ v 62 := u7x0 (d11519 v h) (neg2 b40) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b95 : ¬ v 95 := u5x3 h.g21.c2922 b59 b73 b62 b64
  have b75 : v 75 := u5x3 h.g21.c2919 b59 b73 b62 b64
  have b31 : ¬ v 31 := u4x1 h.g7.c594 (neg2 b25) (neg2 b57) (neg2 b63)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b74 : v 74 := u5x2 h.g14.c1688 b27 b73 b31 b32
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b15 : v 15 := u4x3 (d10805 v h) b24 (neg2 b74) (neg2 b75)
  have b5 : v 5 := u12x0 (d11489 v h) b233 b197 b161 b196 b160 b198 b234 b162 b22 b232 b38
  exact u4x4 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b35) (neg2 b40)

theorem d11521 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 31 ∨ ¬ v 75 ∨ ¬ v 63 ∨ v 40 ∨ v 113 ∨ v 27 ∨ ¬ v 35 ∨ ¬ v 57 ∨ ¬ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b39 : ¬ v 39 := u4x1 h.g8.c678 (neg2 b33) (neg2 b57) (neg2 b63)
  have b78 : ¬ v 78 := u5x2 h.g14.c1697 b27 b73 b31 b32
  have b74 : v 74 := u5x2 h.g14.c1688 b27 b73 b31 b32
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b23 : ¬ v 23 := u4x1 h.g5.c482 (neg2 b17) (neg2 b57) (neg2 b63)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b77 : v 77 := u9x0 (d11507 v h) b78 b23 (neg2 b17) (neg2 b74) b40 b39 (neg2 b76) (neg2 b33)
  exact u12x12 (d11438 v h) (neg2 b75) (neg2 b77) b23 b232 b160 b196 b198 b234 b162 b19 b39 b27

theorem d11522 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 75 ∨ ¬ v 63 ∨ v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : ¬ v 39 := u4x1 h.g8.c678 (neg2 b33) (neg2 b57) (neg2 b63)
  have b40 : ¬ v 40 := u6x0 (d11520 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b23 : ¬ v 23 := u4x1 h.g5.c482 (neg2 b17) (neg2 b57) (neg2 b63)
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b77 : v 77 := u9x0 (d11507 v h) b78 b23 (neg2 b17) (neg2 b74) b40 b39 (neg2 b76) (neg2 b33)
  exact u12x12 (d11438 v h) (neg2 b75) (neg2 b77) b23 b232 b160 b196 b198 b234 b162 b19 b39 b27

theorem d11523 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 38 ∨ v 79 ∨ v 39 ∨ v 64 ∨ v 62 ∨ v 40 ∨ ¬ v 57 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u5x0 h.g17.c2031 b77 b38 b39 b40
  have b60 : v 60 := u5x0 h.g21.c3000 b77 b62 b79 b64
  exact u4x4 h.g8.c675 (neg2 b33) (neg2 b36) (neg2 b57) (neg2 b60)

theorem d11525 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 77 ∨ v 38 ∨ ¬ v 70 ∨ v 39 ∨ v 64 ∨ v 62 ∨ v 40 ∨ ¬ v 35 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b3 : ¬ v 3 := u4x0 h.g3.c254 (neg2 b6) (neg2 b33) (neg2 b35)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b34 : v 34 := u5x0 h.g15.c1869 b69 b38 b39 b40
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b71 : v 71 := u5x3 h.g20.c2838 b58 b69 b62 b64
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11527 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 74 ∨ ¬ v 32 ∨ ¬ v 63 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b14 : ¬ v 14 := u4x1 h.g4.c342 (neg2 b3) (neg2 b57) (neg2 b63)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  exact u5x5 h.g10.c1119 b6 b73 b74 b14 b16

theorem d11528 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 114 ∨ v 3 ∨ v 31 ∨ v 39 ∨ ¬ v 75 ∨ v 64 ∨ v 62 ∨ v 40 ∨ v 113 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b26 : ¬ v 26 := u4x1 h.g7.c589 (neg2 b25) (neg2 b57) (neg2 b58)
  have b38 : v 38 := u5x2 h.g15.c1869 b34 b69 b39 b40
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b18 : ¬ v 18 := u7x1 (d11455 v h) (neg2 b115) b3 b62 b64 (neg2 b75) (neg2 b57)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  exact u5x5 h.g12.c1377 b18 b69 b22 (neg2 b75) (neg2 b76)

theorem d11529 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 58 ∨ v 114 ∨ v 3 ∨ v 31 ∨ ¬ v 75 ∨ v 64 ∨ v 62 ∨ v 113 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : v 71 := u5x3 h.g20.c2838 b58 b69 b62 b64
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b26 : v 26 := u9x1 (d11421 v h) b3 b58 b64 b62 b30 b31 b114 b113
  have b18 : v 18 := u5x0 h.g12.c1377 b69 b22 (neg2 b75) (neg2 b76)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d11530 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 62 ∨ v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : ¬ v 40 := u6x0 (d11520 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b75 : v 75 := u5x3 h.g21.c2919 b59 b73 b62 b64
  have b39 : ¬ v 39 := u4x1 h.g8.c678 (neg2 b33) (neg2 b57) (neg2 b63)
  have b31 : ¬ v 31 := u4x1 h.g7.c594 (neg2 b25) (neg2 b57) (neg2 b63)
  have b32 : v 32 := u12x0 (d11521 v h) b31 (neg2 b75) (neg2 b63) b40 b113 b27 (neg2 b35) (neg2 b57) (neg2 b76) b73 (neg2 b33)
  have b74 : ¬ v 74 := u8x0 (d11522 v h) (neg2 b75) (neg2 b63) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b3 : ¬ v 3 := u8x0 (d11527 v h) b74 (neg2 b32) (neg2 b63) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b58 : ¬ v 58 := u14x0 (d11528 v h) b114 b3 b31 b39 (neg2 b75) b64 b62 b40 b113 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b71 : v 71 := u5x3 h.g20.c2838 b58 b69 b62 b64
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b6 : v 6 := u3x2 h.g22.c3145 (neg2 b107) (neg2 b71)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b38 : ¬ v 38 := u12x0 (d11529 v h) b58 b114 b3 b31 (neg2 b75) b64 b62 b113 (neg2 b76) (neg2 b25) (neg2 b33)
  have b77 : v 77 := u9x0 (d11523 v h) b38 b79 b39 b64 b62 b40 (neg2 b57) (neg2 b33)
  exact u14x14 (d11525 v h) (neg2 b6) (neg2 b17) (neg2 b77) b38 (neg2 b70) b39 b64 b62 b40 (neg2 b35) (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)

theorem d11531 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 115 ∨ ¬ v 34 ∨ v 69 ∨ ¬ v 30 ∨ ¬ v 64 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b48 : ¬ v 48 := u4x1 h.g8.c735 (neg2 b41) (neg2 b57) (neg2 b64)
  exact u5x5 h.g17.c2191 b42 b69 b46 (neg2 b87) b48

theorem d11532 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 106 ∨ ¬ v 74 ∨ ¬ v 30 ∨ ¬ v 63 ∨ ¬ v 64 ∨ v 40 ∨ v 113 ∨ ¬ v 35 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b39 : ¬ v 39 := u4x1 h.g8.c678 (neg2 b33) (neg2 b57) (neg2 b63)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b3 : ¬ v 3 := u4x0 h.g3.c254 (neg2 b6) (neg2 b33) (neg2 b35)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b34 : v 34 := u5x0 h.g15.c1869 b69 b38 b39 b40
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b72 : v 72 := u7x1 (d11222 v h) b71 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b87 : ¬ v 87 := u9x0 (d11531 v h) (neg2 b115) (neg2 b34) b69 (neg2 b30) (neg2 b64) (neg2 b57) (neg2 b25) (neg2 b33)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b48 : ¬ v 48 := u4x1 h.g8.c735 (neg2 b41) (neg2 b57) (neg2 b64)
  have b47 : ¬ v 47 := u4x1 h.g8.c734 (neg2 b41) (neg2 b57) (neg2 b63)
  exact u5x5 h.g17.c2194 b42 b69 b46 b47 b48

theorem d11533 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 64 ∨ v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  have b40 : ¬ v 40 := u6x0 (d11520 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b31 : ¬ v 31 := u4x1 h.g7.c594 (neg2 b25) (neg2 b57) (neg2 b63)
  have b75 : ¬ v 75 := u12x2 (d11521 v h) b32 b31 (neg2 b63) b40 b113 b27 (neg2 b35) (neg2 b57) (neg2 b76) b73 (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b74 : v 74 := u5x2 h.g14.c1688 b27 b73 b31 b32
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u13x0 (d11532 v h) (neg2 b106) (neg2 b74) (neg2 b30) (neg2 b63) (neg2 b64) b40 b113 (neg2 b35) (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  exact u5x5 h.g10.c1131 b6 b73 b12 b75 b16

theorem d11534 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 16 ∨ ¬ v 3 ∨ v 234 ∨ v 32 ∨ v 40 ∨ v 113 ∨ ¬ v 35 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b78 : ¬ v 78 := u5x2 h.g14.c1697 b27 b73 b31 b32
  have b74 : v 74 := u5x2 h.g14.c1688 b27 b73 b31 b32
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b14 : v 14 := u5x3 h.g10.c1137 b6 b73 b12 b16
  have b75 : v 75 := u5x3 h.g10.c1131 b6 b73 b12 b16
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b77 : v 77 := u9x0 (d11507 v h) b78 b23 (neg2 b17) (neg2 b74) b40 b39 (neg2 b76) (neg2 b33)
  exact u12x12 (d11438 v h) (neg2 b75) (neg2 b77) b23 b232 b160 b196 b198 b234 b162 b19 b39 b27

theorem d11535 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 62 ∨ v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b64 : v 64 := u7x0 (d11530 v h) b62 b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u7x0 (d11533 v h) (neg2 b64) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b96 : ¬ v 96 := u5x4 h.g21.c2924 b59 b73 b62 b63
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  have b40 : ¬ v 40 := u6x0 (d11520 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b31 : v 31 := u11x0 (d11534 v h) b16 (neg2 b3) b234 b32 b40 b113 (neg2 b35) b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b74 : v 74 := u5x2 h.g10.c1119 b6 b73 b14 b16
  have b70 : ¬ v 70 := u5x2 h.g10.c1128 b6 b73 b14 b16
  have b12 : v 12 := u5x2 h.g10.c1137 b6 b73 b14 b16
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b75 : v 75 := u5x3 h.g14.c1700 b27 b73 b30 b32
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b77 : v 77 := u9x0 (d11507 v h) b78 b23 (neg2 b17) (neg2 b74) b40 b39 (neg2 b76) (neg2 b33)
  exact u12x12 (d11438 v h) (neg2 b75) (neg2 b77) b23 b232 b160 b196 b198 b234 b162 b19 b39 b27

theorem d11536 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 31 ∨ v 62 ∨ v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b3 : ¬ v 3 := u7x0 (d11535 v h) b62 b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b64 : v 64 := u7x0 (d11530 v h) b62 b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u7x0 (d11533 v h) (neg2 b64) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b96 : ¬ v 96 := u5x4 h.g21.c2924 b59 b73 b62 b63
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  have b40 : ¬ v 40 := u6x0 (d11520 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b38 : ¬ v 38 := u11x6 (d11508 v h) b27 b113 (neg2 b74) b32 b40 b247 (neg2 b31) b73 (neg2 b25) (neg2 b33)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b34 : v 34 := u5x0 h.g15.c1869 b69 b38 b39 b40
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b72 : v 72 := u5x4 h.g20.c2842 b58 b69 b62 b63
  have b75 : ¬ v 75 := u5x1 (d11505 v h) b17 b113 (neg2 b74) (neg2 b76)
  have b115 : v 115 := u5x2 (d10984 v h) b17 (neg2 b74) (neg2 b76) b113
  have b30 : v 30 := u5x2 h.g14.c1700 b27 b73 b75 b32
  have b6 : v 6 := u5x0 h.g10.c1121 b73 (neg2 b70) b75 (neg2 b72)
  have b87 : ¬ v 87 := u9x0 (d11531 v h) (neg2 b115) (neg2 b34) b69 (neg2 b30) (neg2 b64) (neg2 b57) (neg2 b25) (neg2 b33)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b48 : ¬ v 48 := u4x1 h.g8.c735 (neg2 b41) (neg2 b57) (neg2 b64)
  exact u5x5 h.g18.c2275 b43 b73 b46 b47 b48

theorem d11537 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 75 ∨ v 39 ∨ v 3 ∨ v 63 ∨ v 62 ∨ v 40 ∨ v 113 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b34 : v 34 := u5x0 h.g15.c1869 b69 b38 b39 b40
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b72 : v 72 := u5x4 h.g20.c2842 b58 b69 b62 b63
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  exact u5x5 h.g12.c1377 b18 b69 b22 (neg2 b75) (neg2 b76)

theorem d11538 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 30 ∨ v 3 ∨ v 63 ∨ v 32 ∨ v 62 ∨ v 113 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b71 : v 71 := u5x3 h.g14.c1619 b26 b69 b30 b32
  have b72 : v 72 := u5x4 h.g20.c2842 b58 b69 b62 b63
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d11539 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 38 ∨ ¬ v 75 ∨ ¬ v 31 ∨ v 3 ∨ v 32 ∨ v 113 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b18 : ¬ v 18 := u11x1 (d11510 v h) (neg2 b17) b3 b113 b114 b32 (neg2 b38) (neg2 b31) (neg2 b57) (neg2 b25) (neg2 b33)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  exact u5x5 h.g12.c1377 b18 b69 b22 (neg2 b75) (neg2 b76)

theorem d11540 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 62 ∨ v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u7x0 (d11535 v h) b62 b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b64 : v 64 := u7x0 (d11530 v h) b62 b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u7x0 (d11533 v h) (neg2 b64) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  have b40 : ¬ v 40 := u6x0 (d11520 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b74 : ¬ v 74 := u8x0 (d11536 v h) (neg2 b31) b62 b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b75 : v 75 := u5x3 h.g14.c1682 b27 b73 b74 b32
  have b30 : ¬ v 30 := u12x0 (d11537 v h) (neg2 b75) b39 b3 b63 b62 b40 b113 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b34 : ¬ v 34 := u10x0 (d11538 v h) b30 b3 b63 b32 b62 b113 (neg2 b57) (neg2 b25) (neg2 b33)
  have b38 : v 38 := u5x2 h.g15.c1869 b34 b69 b39 b40
  have b17 : ¬ v 17 := u11x0 (d11539 v h) (neg2 b38) (neg2 b75) (neg2 b31) b3 b32 b113 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d11541 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 38 ∨ ¬ v 74 ∨ v 31 ∨ v 3 ∨ v 63 ∨ v 40 ∨ v 113 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b116 : ¬ v 116 := u8x0 (d11476 v h) b3 (neg2 b75) b63 b31 (neg2 b57) (neg2 b76) (neg2 b25)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : ¬ v 83 := u5x3 h.g15.c1866 b34 b69 b38 b40
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d11542 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ ¬ v 74 ∨ v 3 ∨ v 63 ∨ v 62 ∨ v 113 ∨ ¬ v 57 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b17 : v 17 := u5x0 (d10984 v h) (neg2 b74) b115 (neg2 b76) b113
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  exact u5x5 h.g20.c2842 b58 b69 b62 b63 b72

theorem d11543 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u6x0 (d11520 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b64 : v 64 := u7x0 (d11530 v h) b62 b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  have b63 : ¬ v 63 := u7x0 (d11533 v h) (neg2 b64) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b3 : ¬ v 3 := u7x0 (d11535 v h) b62 b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b31 : ¬ v 31 := u7x0 (d11540 v h) b62 b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b74 : v 74 := u5x2 h.g14.c1688 b27 b73 b31 b32
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b75 : ¬ v 75 := u12x0 (d11541 v h) b38 (neg2 b74) b31 b3 b63 b40 b113 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b115 : v 115 := u8x0 (d11542 v h) (neg2 b74) b3 b63 b62 b113 (neg2 b57) (neg2 b76)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b34 : v 34 := u5x0 h.g15.c1866 b69 b38 (neg2 b83) b40
  have b72 : v 72 := u7x1 (d11222 v h) b71 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b87 : ¬ v 87 := u9x0 (d11531 v h) (neg2 b115) (neg2 b34) b69 (neg2 b30) (neg2 b64) (neg2 b57) (neg2 b25) (neg2 b33)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b48 : ¬ v 48 := u4x1 h.g8.c735 (neg2 b41) (neg2 b57) (neg2 b64)
  exact u5x5 h.g17.c2215 b42 (neg2 b85) b46 b71 b48

theorem d11544 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 34 ∨ v 69 ∨ ¬ v 75 ∨ ¬ v 62 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : ¬ v 22 := u4x1 h.g5.c481 (neg2 b17) (neg2 b57) (neg2 b62)
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  exact u5x5 h.g12.c1377 b18 b69 b22 (neg2 b75) (neg2 b76)

theorem d11545 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 32 ∨ v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b62 : v 62 := u6x0 (d11543 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b75 : v 75 := u5x3 h.g14.c1700 b27 b73 b30 b32
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  have b40 : ¬ v 40 := u6x0 (d11520 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b34 : v 34 := u5x0 h.g15.c1869 b69 b38 b39 b40
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b71 : v 71 := u5x3 h.g14.c1619 b26 b69 b30 b32
  have b17 : ¬ v 17 := u8x0 (d11544 v h) (neg2 b34) b69 (neg2 b75) (neg2 b62) (neg2 b57) (neg2 b76) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b74 : ¬ v 74 := u5x3 (d11505 v h) b17 (neg2 b75) b113 (neg2 b76)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b3 : v 3 := u3x2 h.g23.c3203 (neg2 b114) (neg2 b70)
  have b6 : v 6 := u3x2 h.g22.c3145 (neg2 b107) (neg2 b71)
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d11546 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u6x0 (d11543 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b40 : ¬ v 40 := u6x0 (d11520 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  have b75 : v 75 := u5x3 h.g14.c1700 b27 b73 b30 b32
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  have b69 : v 69 := u7x0 (d11545 v h) b32 b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b16 : v 16 := u5x4 h.g10.c1137 b6 b73 b12 b14
  have b64 : ¬ v 64 := u4x3 h.g4.c343 (neg2 b3) (neg2 b16) (neg2 b57)
  have b74 : v 74 := u5x2 h.g21.c2907 b59 b73 b63 b64
  have b94 : ¬ v 94 := u5x2 h.g21.c2916 b59 b73 b63 b64
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b77 : v 77 := u9x0 (d11507 v h) b78 b23 (neg2 b17) (neg2 b74) b40 b39 (neg2 b76) (neg2 b33)
  exact u13x13 (d11435 v h) (neg2 b77) b197 b233 b161 b23 b232 b160 b196 b198 b234 b162 b39 b27

theorem d11547 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : v 32 := u6x0 (d11546 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b64 : ¬ v 64 := u4x3 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57)
  have b62 : v 62 := u6x0 (d11543 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : ¬ v 40 := u6x0 (d11520 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b14 : v 14 := u5x3 h.g11.c1164 b6 (neg2 b69) b12 b16
  have b75 : v 75 := u5x3 h.g11.c1158 b6 (neg2 b69) b12 b16
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b74 : v 74 := u5x2 h.g21.c2907 b59 b73 b63 b64
  have b94 : ¬ v 94 := u5x2 h.g21.c2916 b59 b73 b63 b64
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b77 : v 77 := u9x0 (d11507 v h) b78 b23 (neg2 b17) (neg2 b74) b40 b39 (neg2 b76) (neg2 b33)
  exact u13x13 (d11435 v h) (neg2 b77) b197 b233 b161 b23 b232 b160 b196 b198 b234 b162 b39 b27

theorem d11548 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 75 ∨ v 69 ∨ v 64 ∨ ¬ v 62 ∨ v 40 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  have b22 : ¬ v 22 := u4x1 h.g5.c481 (neg2 b17) (neg2 b57) (neg2 b62)
  have b34 : ¬ v 34 := u8x1 (d11544 v h) (neg2 b17) b69 (neg2 b75) (neg2 b62) (neg2 b57) (neg2 b76) (neg2 b33)
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b18 : v 18 := u5x0 h.g12.c1377 b69 b22 (neg2 b75) (neg2 b76)
  have b39 : v 39 := u5x3 h.g15.c1869 b34 b69 b38 b40
  have b77 : ¬ v 77 := u10x0 (d11506 v h) b138 b210 b174 b246 b175 b211 b139 b247 b30
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b20 : v 20 := u5x0 h.g13.c1458 b77 b22 (neg2 b75) (neg2 b76)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  exact u5x5 h.g21.c2988 b60 b77 b78 b63 b64

theorem d11549 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u6x0 (d11547 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b32 : v 32 := u6x0 (d11546 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b64 : ¬ v 64 := u4x3 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57)
  have b62 : v 62 := u6x0 (d11543 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : ¬ v 40 := u6x0 (d11520 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b17 : ¬ v 17 := u10x0 (d11548 v h) (neg2 b75) b69 b64 (neg2 b62) b40 (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b74 : ¬ v 74 := u5x3 (d11505 v h) b17 (neg2 b75) b113 (neg2 b76)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b63 : v 63 := u5x3 h.g21.c2907 b59 b73 b74 b64
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b3 : ¬ v 3 := u8x0 (d11527 v h) b74 (neg2 b32) (neg2 b63) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  exact u3x3 h.g23.c3203 (neg2 b114) (neg2 b70) b3

theorem d11550 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 63 ∨ v 157 ∨ v 155 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 26 ∨ ¬ v 34 ∨ ¬ v 83 ∨ ¬ v 158 ∨ v 78 ∨ v 232 ∨ ¬ v 18 ∨ v 80 ∨ ¬ v 74 ∨ v 38 ∨ ¬ v 62 ∨ v 40 ∨ v 27 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b34) (neg2 b35)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b36 : v 36 := u5x0 h.g17.c2028 b77 b38 (neg2 b83) b40
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b22 : ¬ v 22 := u4x0 h.g6.c502 (neg2 b23) (neg2 b62) (neg2 b63)
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b5 : v 5 := u12x0 (d11489 v h) b233 b197 b161 b196 b160 b198 b234 b162 b22 b232 b38
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d11551 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 34 ∨ ¬ v 115 ∨ v 69 ∨ ¬ v 32 ∨ ¬ v 62 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b46 : ¬ v 46 := u4x1 h.g8.c733 (neg2 b41) (neg2 b57) (neg2 b62)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  exact u5x5 h.g17.c2191 b42 b69 b46 (neg2 b87) b48

theorem d11552 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 6 ∨ v 78 ∨ v 232 ∨ v 80 ∨ ¬ v 74 ∨ v 69 ∨ ¬ v 32 ∨ ¬ v 62 ∨ v 40 ∨ ¬ v 35 ∨ ¬ v 57 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b3 : ¬ v 3 := u4x0 h.g3.c254 (neg2 b6) (neg2 b33) (neg2 b35)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b34 : v 34 := u5x0 h.g15.c1866 b69 b38 (neg2 b83) b40
  have b72 : v 72 := u7x1 (d11222 v h) b71 (neg2 b57) b69 b38 (neg2 b25) (neg2 b33)
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b34) (neg2 b35)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b87 : ¬ v 87 := u9x0 (d11551 v h) (neg2 b34) (neg2 b115) b69 (neg2 b32) (neg2 b62) (neg2 b57) (neg2 b25) (neg2 b33)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b36 : v 36 := u5x0 h.g17.c2028 b77 b38 (neg2 b83) b40
  have b63 : ¬ v 63 := u21x1 (d11550 v h) b77 b157 b155 b198 b234 b162 b26 (neg2 b34) (neg2 b83) (neg2 b158) b78 b232 (neg2 b18) b80 (neg2 b74) b38 (neg2 b62) b40 b27 (neg2 b35)
  have b60 : ¬ v 60 := u4x3 h.g8.c675 (neg2 b33) (neg2 b36) (neg2 b57)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d11553 (v : Nat → Prop) (h : Inputs v) : v 113 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : ¬ v 113 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b40 : ¬ v 40 := u6x0 (d11520 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b62 : v 62 := u6x0 (d11543 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b32 : v 32 := u6x0 (d11546 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b64 : ¬ v 64 := u4x3 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b57)
  have b69 : ¬ v 69 := u6x0 (d11547 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : ¬ v 75 := u6x0 (d11549 v h) b113 (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b74 : v 74 := u5x2 h.g21.c2901 b59 b73 b75 b64
  have b80 : ¬ v 80 := u5x4 h.g14.c1699 b27 b73 b30 b75
  have b94 : ¬ v 94 := u5x2 h.g21.c2910 b59 b73 b75 b64
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b114 : ¬ v 114 := u4x0 (d11248 v h) (neg2 b102) (neg2 b74) (neg2 b33)
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b3 : ¬ v 3 := u4x0 h.g3.c254 (neg2 b6) (neg2 b33) (neg2 b35)
  have b115 : ¬ v 115 := u15x0 (d11552 v h) (neg2 b6) b78 b232 b80 (neg2 b74) b69 (neg2 b32) (neg2 b62) b40 (neg2 b35) (neg2 b57) (neg2 b76) (neg2 b25) (neg2 b33)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b17 : v 17 := u5x0 (d10984 v h) (neg2 b74) b115 (neg2 b76) b113
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b39 : v 39 := u5x3 h.g15.c1869 b34 b69 b38 b40
  have b31 : v 31 := u5x3 h.g14.c1623 b26 b69 b30 b72
  exact u4x4 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d11554 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 62 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : v 113 := u5x0 (d11553 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b15 : v 15 := u5x4 h.g9.c893 b5 b73 b11 b13
  exact u4x4 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25) (neg2 b32)

theorem d11555 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 69 ∨ v 39 ∨ v 38 ∨ ¬ v 1 ∨ ¬ v 81 ∨ v 59 ∨ v 27 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b34 : v 34 := u5x0 h.g15.c1869 b69 b38 b39 b40
  have b36 : v 36 := u5x0 h.g17.c2058 (neg2 b81) b38 b39 b40
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b7 : ¬ v 7 := u4x1 h.g1.c87 (neg2 b1) (neg2 b33) (neg2 b36)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b50 : v 50 := u5x3 h.g36.c4545 b26 b132 (neg2 b158) b58
  have b168 : v 168 := u5x2 h.g37.c4777 b27 b132 (neg2 b199) b59
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b49 : ¬ v 49 := u4x2 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  exact u4x4 (d9115 v h) b52 (neg2 b168) (neg2 b240) b49

theorem d11556 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 62 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  have b113 : v 113 := u5x0 (d11553 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b31 : ¬ v 31 := u7x3 (d11517 v h) (neg2 b1) (neg2 b62) (neg2 b40) (neg2 b57) (neg2 b25) (neg2 b33)
  exact u5x5 h.g15.c1706 b27 b73 b30 b31 b32

theorem d11557 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : v 113 := u5x0 (d11553 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  have b39 : ¬ v 39 := u6x0 (d11554 v h) (neg2 b62) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b40 : ¬ v 40 := u6x0 (d11556 v h) (neg2 b62) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b36 : v 36 := u5x0 h.g17.c2058 (neg2 b81) b38 b39 b40
  have b69 : v 69 := u11x1 (d11555 v h) b40 b39 b38 (neg2 b1) (neg2 b81) b59 b27 (neg2 b57) (neg2 b25) (neg2 b33)
  have b7 : ¬ v 7 := u4x1 h.g1.c87 (neg2 b1) (neg2 b33) (neg2 b36)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b33) (neg2 b36)
  have b168 : v 168 := u5x2 h.g37.c4777 b27 b132 (neg2 b199) b59
  exact u3x3 h.g45.c6441 (neg2 b262) (neg2 b168) b8

theorem d11558 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 40 ∨ v 71 ∨ v 79 ∨ ¬ v 3 ∨ ¬ v 1 ∨ ¬ v 81 ∨ ¬ v 35 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : v 34 := u5x0 h.g16.c1890 (neg2 b81) b38 b71 b40
  have b36 : v 36 := u5x0 h.g17.c2052 (neg2 b81) b38 b79 b40
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g8.c675 (neg2 b33) (neg2 b36) (neg2 b57)
  have b7 : ¬ v 7 := u4x1 h.g1.c87 (neg2 b1) (neg2 b33) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b33) (neg2 b36)
  have b44 : ¬ v 44 := u4x3 h.g7.c630 (neg2 b35) (neg2 b36) (neg2 b43)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b204 : ¬ v 204 := u5x3 h.g38.c4958 b8 b122 b44 b60
  exact u5x5 h.g36.c4539 b26 b132 (neg2 b158) b204 b58

theorem d11559 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 71 ∨ ¬ v 43 ∨ ¬ v 3 ∨ v 62 ∨ ¬ v 70 ∨ ¬ v 1 ∨ ¬ v 35 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b43)
  have b72 : v 72 := u4x0 (d7862 v h) b71 b2 b11
  have b54 : v 54 := u5x3 h.g41.c5530 b12 b122 b46 b62
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b51 : ¬ v 51 := u4x2 h.g7.c660 (neg2 b35) (neg2 b38) (neg2 b54)
  exact u6x6 (d8516 v h) (neg2 b70) b6 b198 b51 (neg2 b199) b5

theorem d11560 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : ¬ v 62 := u5x0 (d11557 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : v 113 := u5x0 (d11553 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b101 : ¬ v 101 := u2x0 (d8145 v h) (neg2 b113)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b38 : ¬ v 38 := u9x0 (d11559 v h) b71 (neg2 b43) (neg2 b3) b62 (neg2 b70) (neg2 b1) (neg2 b35) (neg2 b33)
  have b40 : v 40 := u11x1 (d11558 v h) b38 b71 b79 (neg2 b3) (neg2 b1) (neg2 b81) (neg2 b35) (neg2 b57) (neg2 b25) (neg2 b33)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b14 : v 14 := u5x3 h.g10.c1128 b6 b73 (neg2 b70) b16
  exact u4x4 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57) (neg2 b63)

theorem d11561 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : ¬ v 62 := u5x0 (d11557 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b113 : v 113 := u5x0 (d11553 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b31 : ¬ v 31 := u4x1 h.g7.c594 (neg2 b25) (neg2 b57) (neg2 b63)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b11 : v 11 := u5x2 h.g9.c893 b5 b73 b13 b15
  exact u4x4 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25) (neg2 b30)

theorem d11562 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 57 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : ¬ v 40 := u5x0 (d11561 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b3 : ¬ v 3 := u5x0 (d11560 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b113 : v 113 := u5x0 (d11553 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b39 : ¬ v 39 := u4x1 h.g8.c678 (neg2 b33) (neg2 b57) (neg2 b63)
  have b31 : ¬ v 31 := u4x1 h.g7.c594 (neg2 b25) (neg2 b57) (neg2 b63)
  have b38 : v 38 := u11x3 (d11555 v h) b40 b69 b39 (neg2 b1) (neg2 b81) b59 b27 (neg2 b57) (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b32 : ¬ v 32 := u7x2 (d11461 v h) (neg2 b1) (neg2 b63) (neg2 b38) (neg2 b57) (neg2 b25) (neg2 b33)
  exact u5x5 h.g15.c1706 b27 b73 b30 b31 b32

theorem d11563 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 64 ∨ v 40 ∨ v 69 ∨ ¬ v 1 ∨ ¬ v 81 ∨ v 59 ∨ v 27 ∨ ¬ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b38 : ¬ v 38 := u7x2 (d11503 v h) (neg2 b1) (neg2 b64) (neg2 b31) (neg2 b57) (neg2 b25) (neg2 b33)
  exact u11x11 (d11555 v h) b40 b69 b39 b38 (neg2 b1) (neg2 b81) b59 b27 (neg2 b57) (neg2 b25) (neg2 b33)

theorem d11564 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 73 ∨ ¬ v 33 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b35 : v 35 := u5x0 (d11518 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b113 : v 113 := u5x0 (d11553 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b62 : ¬ v 62 := u5x0 (d11557 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b3 : ¬ v 3 := u5x0 (d11560 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b40 : ¬ v 40 := u5x0 (d11561 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u5x0 (d11562 v h) (neg2 b57) b73 (neg2 b25) (neg2 b33)
  have b64 : v 64 := u5x4 h.g21.c2925 b59 b73 b62 b63
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  have b31 : ¬ v 31 := u11x0 (d11563 v h) (neg2 b64) b40 b69 (neg2 b1) (neg2 b81) b59 b27 (neg2 b57) (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b39 : ¬ v 39 := u7x3 (d11493 v h) (neg2 b1) (neg2 b30) (neg2 b64) (neg2 b57) (neg2 b25) (neg2 b33)
  exact u11x11 (d11555 v h) b40 b69 b39 b38 (neg2 b1) (neg2 b81) b59 b27 (neg2 b57) (neg2 b25) (neg2 b33)

theorem d11565 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 74 ∨ ¬ v 17 ∨ v 251 ∨ ¬ v 1 ∨ ¬ v 76 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d11566 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 195 ∨ ¬ v 17 ∨ v 38 ∨ v 251 ∨ ¬ v 1 ∨ v 40 ∨ ¬ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b39 : ¬ v 39 := u7x0 (d11565 v h) (neg2 b74) (neg2 b17) b251 (neg2 b1) (neg2 b76) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1950 b73 b38 b39 b40
  have b69 : v 69 := u5x1 h.g15.c1869 b34 b38 b39 b40
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  exact u7x7 (d11410 v h) b6 (neg2 b70) b198 b19 b195 (neg2 b199) b105

theorem d11567 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 32 ∨ v 63 ∨ v 27 ∨ v 59 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b96 : ¬ v 96 := u5x4 h.g21.c2924 b59 b73 b62 b63
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b54 : v 54 := u5x3 h.g41.c5485 b11 b38 b153 b62
  have b189 : v 189 := u5x3 h.g41.c5479 b11 b38 b153 b62
  have b49 : ¬ v 49 := u4x2 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b54)
  have b17 : v 17 := u4x1 (d7998 v h) (neg2 b189) b57 b163
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b74 : ¬ v 74 := u10x0 (d11566 v h) b195 (neg2 b17) b38 b251 (neg2 b1) b40 (neg2 b76) b73 (neg2 b33)
  have b31 : v 31 := u5x3 h.g14.c1688 b27 b73 b74 b32
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b55 : ¬ v 55 := u4x3 h.g7.c586 (neg2 b30) (neg2 b31) (neg2 b54)
  exact u5x5 h.g43.c5810 b13 b39 b153 b55 b63

theorem d11568 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 195 ∨ ¬ v 17 ∨ v 39 ∨ ¬ v 75 ∨ v 96 ∨ v 59 ∨ ¬ v 1 ∨ v 40 ∨ v 93 ∨ ¬ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b35 : v 35 := u5x0 h.g16.c1950 b73 b38 b39 b40
  have b74 : ¬ v 74 := u10x0 (d11566 v h) b195 (neg2 b17) b38 b251 (neg2 b1) b40 (neg2 b76) b73 (neg2 b33)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b94 : ¬ v 94 := u3x1 h.g28.c3738 (neg2 b196) b59
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d11569 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 63 ∨ v 27 ∨ v 59 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b96 : ¬ v 96 := u5x4 h.g21.c2924 b59 b73 b62 b63
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b30 : ¬ v 30 := u11x0 (d11567 v h) b32 b63 b27 b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  have b75 : v 75 := u5x3 h.g14.c1700 b27 b73 b30 b32
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b189 : v 189 := u5x3 h.g42.c5804 b13 b39 b153 b63
  have b55 : v 55 := u5x3 h.g43.c5810 b13 b39 b153 b63
  have b17 : v 17 := u4x1 (d7998 v h) (neg2 b189) b57 b163
  have b49 : ¬ v 49 := u4x2 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b55)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b38 : v 38 := u13x0 (d11568 v h) b195 (neg2 b17) b39 (neg2 b75) b96 b59 (neg2 b1) b40 b93 (neg2 b76) b73 (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  exact u7x7 (d11504 v h) b11 b210 b174 b246 b175 b211 b247

theorem d11570 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 78 ∨ v 15 ∨ v 63 ∨ v 59 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b189 : v 189 := u5x3 h.g42.c5804 b13 b39 b153 b63
  have b7 : v 7 := u4x1 (d7906 v h) b78 b15 b13
  have b17 : v 17 := u4x1 (d7998 v h) (neg2 b189) b57 b163
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b21 : v 21 := u5x1 h.g13.c1497 b20 b78 b23 (neg2 b76)
  have b37 : v 37 := u5x1 h.g17.c2067 b36 b78 b39 b40
  exact u4x4 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33) (neg2 b37)

theorem d11571 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 17 ∨ v 39 ∨ v 31 ∨ v 78 ∨ v 15 ∨ v 251 ∨ v 27 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b11 : v 11 := u4x0 (d7870 v h) b13 b15 b2
  have b7 : v 7 := u4x1 (d7906 v h) b78 b15 b13
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1950 b73 b38 b39 b40
  have b80 : ¬ v 80 := u5x4 h.g15.c1705 b27 b73 b30 b31
  have b77 : v 77 := u5x1 h.g16.c2011 b36 b78 b39 b80
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b74 : v 74 := u8x0 (d11411 v h) b5 b13 (neg2 b1) b31 b27 b73 (neg2 b25)
  exact u10x10 (d11566 v h) (neg2 b74) b195 (neg2 b17) b38 b251 (neg2 b1) b40 (neg2 b76) b73 (neg2 b33)

theorem d11572 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 23 ∨ ¬ v 17 ∨ v 39 ∨ v 26 ∨ v 27 ∨ ¬ v 1 ∨ v 40 ∨ ¬ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b77 : v 77 := u5x1 h.g16.c2013 b36 b78 b39 b40
  have b37 : v 37 := u5x1 h.g17.c2067 b36 b78 b39 b40
  have b9 : ¬ v 9 := u4x1 h.g1.c88 (neg2 b1) (neg2 b33) (neg2 b37)
  have b29 : ¬ v 29 := u4x1 h.g6.c508 (neg2 b25) (neg2 b33) (neg2 b37)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b20 : v 20 := u5x0 h.g13.c1497 b21 b78 b23 (neg2 b76)
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b288 : v 288 := u5x4 h.g47.c6660 (neg2 b77) b285 b286 b287
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b244 : v 244 := u2x1 h.g47.c6652 (neg2 b288)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u3x0 h.g46.c6524 (neg2 b244) b29
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d11573 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 39 ∨ v 31 ∨ v 15 ∨ v 26 ∨ v 251 ∨ v 27 ∨ v 59 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b13 : v 13 := u13x0 (d11571 v h) (neg2 b17) b39 b31 b78 b15 b251 b27 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b36 : v 36 := u11x0 (d11572 v h) b23 (neg2 b17) b39 b26 b27 (neg2 b1) b40 (neg2 b76) (neg2 b25) (neg2 b33)
  have b28 : ¬ v 28 := u4x1 h.g6.c507 (neg2 b25) (neg2 b33) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c87 (neg2 b1) (neg2 b33) (neg2 b36)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b33) (neg2 b36)
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b79 : v 79 := u4x0 (d7900 v h) b78 b15 b7
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b168 : v 168 := u5x2 h.g37.c4777 b27 b132 (neg2 b199) b59
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b165 : v 165 := u5x2 h.g26.c3556 (neg2 b168) b164 b166 b167
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : ¬ v 74 := u3x1 h.g26.c3535 (neg2 b165) b20
  exact u2x2 h.g22.c3135 (neg2 b106) b74

theorem d11574 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 15 ∨ v 26 ∨ v 251 ∨ v 63 ∨ v 27 ∨ v 59 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b31 : ¬ v 31 := u10x0 (d11570 v h) b78 b15 b63 b59 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b17 : ¬ v 17 := u13x0 (d11573 v h) b39 b31 b15 b26 b251 b27 b59 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b13 : v 13 := u5x0 h.g42.c5804 b39 b153 b189 b63
  have b225 : v 225 := u5x4 h.g44.c6127 b15 b40 b153 b189
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b47 : v 47 := u5x2 h.g44.c6071 b31 b39 b55 b63
  have b168 : v 168 := u5x2 h.g44.c6053 b31 b39 b55 b63
  have b23 : v 23 := u5x0 h.g43.c5972 b39 b163 b55 b63
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b60 : v 60 := u9x0 (d9087 v h) (neg2 b168) b382 b354 b326 b93 b356 b328 b384
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  have b4 : ¬ v 4 := u4x0 h.g4.c345 (neg2 b8) (neg2 b58) (neg2 b60)
  have b5 : ¬ v 5 := u4x0 h.g1.c129 (neg2 b13) (neg2 b43) (neg2 b47)
  have b19 : ¬ v 19 := u4x0 h.g5.c437 (neg2 b23) (neg2 b43) (neg2 b47)
  have b3 : v 3 := u5x3 (d10718 v h) (neg2 b225) b4 b41 b2
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  exact u7x7 (d11410 v h) b6 (neg2 b70) b198 b19 b195 (neg2 b199) b105

theorem d11575 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 39 ∨ ¬ v 32 ∨ v 59 ∨ ¬ v 1 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b11 : v 11 := u4x0 (d7870 v h) b13 b15 b2
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b51 : v 51 := u5x0 h.g19.c2600 b73 b54 b55 b56
  have b35 : ¬ v 35 := u4x1 h.g7.c646 (neg2 b33) (neg2 b49) (neg2 b51)
  have b5 : ¬ v 5 := u4x1 h.g1.c142 (neg2 b1) (neg2 b49) (neg2 b51)
  exact u5x5 h.g36.c4669 b5 b35 b153 (neg2 b199) b59

theorem d11576 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 64 ∨ v 27 ∨ v 59 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b96 : ¬ v 96 := u5x4 h.g21.c2924 b59 b73 b62 b63
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b32 : v 32 := u10x0 (d11569 v h) b63 b27 b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b26 : ¬ v 26 := u4x0 h.g7.c601 (neg2 b32) (neg2 b58) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b31 : ¬ v 31 := u10x0 (d11570 v h) b78 b15 b63 b59 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u12x0 (d11574 v h) b15 b26 b251 b63 b27 b59 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b11 : v 11 := u4x0 (d7870 v h) b13 b15 b2
  have b7 : v 7 := u4x1 (d7906 v h) b78 b15 b13
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  have b80 : ¬ v 80 := u5x4 h.g15.c1705 b27 b73 b30 b31
  have b49 : ¬ v 49 := u8x0 (d11575 v h) (neg2 b39) (neg2 b32) b59 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b17 : v 17 := u4x3 (d8001 v h) b49 b57 b163
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b74 : ¬ v 74 := u7x1 (d11565 v h) (neg2 b39) (neg2 b17) b251 (neg2 b1) (neg2 b76) (neg2 b33)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1497 b20 b78 b23 (neg2 b76)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : v 79 := u5x3 h.g17.c2077 b36 b37 b38 b80
  exact u3x3 h.g22.c3146 (neg2 b107) (neg2 b79) b27

theorem d11577 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 78 ∨ v 31 ∨ ¬ v 32 ∨ v 27 ∨ v 59 ∨ ¬ v 1 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b49 : ¬ v 49 := u8x0 (d11575 v h) (neg2 b39) (neg2 b32) b59 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b11 : v 11 := u4x0 (d7870 v h) b13 b15 b2
  have b7 : v 7 := u4x1 (d7906 v h) b78 b15 b13
  have b17 : v 17 := u4x3 (d8001 v h) b49 b57 b163
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b80 : ¬ v 80 := u5x4 h.g15.c1705 b27 b73 b30 b31
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b21 : v 21 := u5x1 h.g13.c1497 b20 b78 b23 (neg2 b76)
  have b74 : ¬ v 74 := u7x1 (d11565 v h) (neg2 b39) (neg2 b17) b251 (neg2 b1) (neg2 b76) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b79 : v 79 := u5x3 h.g17.c2077 b36 b37 b38 b80
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  exact u3x3 h.g22.c3146 (neg2 b107) (neg2 b79) b27

theorem d11578 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 26 ∨ v 31 ∨ ¬ v 32 ∨ v 27 ∨ v 59 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b39 : ¬ v 39 := u10x0 (d11577 v h) b78 b31 (neg2 b32) b27 b59 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b251 : v 251 := u13x5 (d11573 v h) (neg2 b17) b39 b31 b15 b26 b27 b59 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b96 : v 96 := u2x1 h.g32.c4087 (neg2 b251)
  have b23 : v 23 := u3x2 h.g32.c4090 (neg2 b251) (neg2 b76)
  have b75 : v 75 := u5x3 h.g21.c2918 b59 b73 b62 (neg2 b96)
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b74 : ¬ v 74 := u4x1 (d10805 v h) b24 (neg2 b75) b15
  have b35 : v 35 := u5x0 h.g16.c1932 b73 b74 b39 b40
  have b5 : v 5 := u5x0 h.g9.c875 b73 b74 b13 b15
  exact u4x4 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33) (neg2 b35)

theorem d11579 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 368 ∨ ¬ v 267 ∨ v 365 ∨ ¬ v 63 ∨ ¬ v 64 ∨ ¬ v 58 ∨ ¬ v 158 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : ¬ v 18 := u4x0 h.g5.c488 (neg2 b23) (neg2 b58) (neg2 b63)
  have b24 : ¬ v 24 := u4x1 h.g6.c504 (neg2 b23) (neg2 b63) (neg2 b64)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b367 : v 367 := u5x3 h.g54.c7323 (neg2 b76) b365 b366 b368
  exact u2x2 h.g54.c7307 (neg2 b367) b220

theorem d11580 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 23 ∨ v 256 ∨ v 56 ∨ ¬ v 267 ∨ v 148 ∨ v 270 ∨ v 31 ∨ ¬ v 63 ∨ ¬ v 64 ∨ v 271 ∨ v 27 ∨ v 163 ∨ v 2 ∨ v 40 ∨ v 249 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b368 : ¬ v 368 := u2x0 h.g54.c7315 b256
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b235 : v 235 := u5x4 h.g44.c6295 b24 b40 b163 b56
  have b367 : ¬ v 367 := u2x0 h.g54.c7307 b220
  have b184 : v 184 := u4x1 h.g44.c6072 b148 b220 b256
  have b272 : ¬ v 272 := u3x0 h.g46.c6523 (neg2 b235) b27
  have b366 : v 366 := u5x2 h.g54.c7323 (neg2 b76) b365 b367 b368
  have b16 : v 16 := u3x2 h.g45.c6445 (neg2 b262) (neg2 b184)
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b180 : ¬ v 180 := u3x1 h.g54.c7306 (neg2 b366) b23
  have b14 : ¬ v 14 := u4x0 h.g4.c364 (neg2 b16) (neg2 b63) (neg2 b64)
  have b144 : ¬ v 144 := u3x1 h.g45.c6502 (neg2 b269) b31
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  exact u4x4 h.g33.c4095 (neg2 b252) b249 b250 b251

theorem d11581 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 64 ∨ v 27 ∨ v 59 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u10x0 (d11576 v h) (neg2 b64) b27 b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b31 : ¬ v 31 := u4x0 h.g7.c616 (neg2 b32) (neg2 b63) (neg2 b64)
  have b26 : ¬ v 26 := u4x0 h.g7.c601 (neg2 b32) (neg2 b58) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b17 : ¬ v 17 := u12x0 (d11578 v h) b26 b31 (neg2 b32) b27 b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49)
  have b256 : ¬ v 256 := u5x4 h.g44.c6128 b15 b40 b153 b189
  have b225 : v 225 := u5x4 h.g44.c6127 b15 b40 b153 b189
  have b368 : ¬ v 368 := u2x0 h.g54.c7315 b256
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b23 : ¬ v 23 := u9x0 (d11579 v h) b368 (neg2 b267) b365 (neg2 b63) (neg2 b64) (neg2 b58) (neg2 b158) (neg2 b76)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b24 : v 24 := u17x0 (d11580 v h) b23 b256 b56 (neg2 b267) b148 b270 b31 (neg2 b63) (neg2 b64) b271 b27 b163 b2 b40 b249 (neg2 b76)
  have b18 : ¬ v 18 := u4x0 h.g5.c489 (neg2 b24) (neg2 b58) (neg2 b64)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  exact u2x2 h.g22.c3143 (neg2 b107) b75

theorem d11582 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 32 ∨ ¬ v 64 ∨ v 27 ∨ ¬ v 58 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b18 : ¬ v 18 := u4x0 h.g5.c489 (neg2 b24) (neg2 b58) (neg2 b64)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b31 : v 31 := u5x3 h.g14.c1688 b27 b73 b74 b32
  have b75 : v 75 := u5x3 h.g14.c1682 b27 b73 b74 b32
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b35 : v 35 := u5x0 h.g16.c1932 b73 b74 b39 b40
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b15 : v 15 := u5x4 h.g9.c875 b5 b73 b74 b13
  have b68 : ¬ v 68 := u4x3 (d7878 v h) b74 b13 b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b17 : ¬ v 17 := u4x2 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b24)
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b61 : v 61 := u5x1 h.g20.c2809 b57 b62 b67 b68
  exact u4x4 h.g6.c501 (neg2 b21) (neg2 b24) (neg2 b61) (neg2 b64)

theorem d11583 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 39 ∨ v 13 ∨ v 32 ∨ ¬ v 63 ∨ ¬ v 64 ∨ v 27 ∨ ¬ v 58 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 57 ∨ ¬ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : v 75 := u5x3 h.g14.c1682 b27 b73 b74 b32
  have b35 : v 35 := u5x0 h.g16.c1932 b73 b74 b39 b40
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b68 : ¬ v 68 := u4x3 (d7878 v h) b74 b13 b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b61 : v 61 := u5x1 h.g20.c2809 b57 b62 b67 b68
  have b14 : ¬ v 14 := u4x1 h.g4.c348 (neg2 b4) (neg2 b58) (neg2 b63)
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b6 : v 6 := u5x0 h.g10.c1128 b73 (neg2 b70) b14 b16
  have b3 : v 3 := u5x0 h.g10.c1099 b10 (neg2 b70) b14 b68
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d11584 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 18 ∨ v 26 ∨ v 39 ∨ v 13 ∨ v 23 ∨ v 27 ∨ ¬ v 58 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b35 : v 35 := u5x0 h.g16.c1932 b73 b74 b39 b40
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b68 : ¬ v 68 := u4x3 (d7878 v h) b74 b13 b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b61 : v 61 := u5x1 h.g20.c2809 b57 b62 b67 b68
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b17 : v 17 := u5x0 h.g12.c1329 b21 b66 b67 (neg2 b76)
  have b20 : v 20 := u5x0 h.g13.c1497 b21 b78 b23 (neg2 b76)
  have b36 : v 36 := u11x0 (d11572 v h) b23 (neg2 b17) b39 b26 b27 (neg2 b1) b40 (neg2 b76) (neg2 b25) (neg2 b33)
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d11585 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 13 ∨ v 215 ∨ v 179 ∨ v 251 ∨ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d11586 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 23 ∨ v 32 ∨ ¬ v 63 ∨ ¬ v 64 ∨ v 27 ∨ ¬ v 58 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b74 : ¬ v 74 := u6x0 (d11585 v h) b13 b215 b179 b251 b23
  have b31 : v 31 := u5x3 h.g14.c1688 b27 b73 b74 b32
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b26 : ¬ v 26 := u4x0 h.g7.c600 (neg2 b31) (neg2 b58) (neg2 b63)
  have b18 : v 18 := u15x0 (d11583 v h) b39 b13 b32 (neg2 b63) (neg2 b64) b27 (neg2 b58) b62 (neg2 b1) b40 b57 (neg2 b76) b73 (neg2 b33)
  exact u14x14 (d11584 v h) b74 (neg2 b18) b26 b39 b13 b23 b27 (neg2 b58) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)

theorem d11587 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 24 ∨ v 32 ∨ ¬ v 63 ∨ ¬ v 64 ∨ v 27 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b31 : ¬ v 31 := u4x3 h.g0.c62 (neg2 b1) (neg2 b13) (neg2 b25)
  have b15 : ¬ v 15 := u4x1 h.g2.c196 (neg2 b13) (neg2 b63) (neg2 b64)
  have b30 : v 30 := u5x2 h.g15.c1706 b27 b73 b31 b32
  have b74 : v 74 := u5x2 h.g14.c1688 b27 b73 b31 b32
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b75 : ¬ v 75 := u4x2 (d10805 v h) b24 (neg2 b74) b15
  have b35 : v 35 := u5x0 h.g16.c1950 b73 b38 b39 b40
  have b5 : v 5 := u4x2 (d7891 v h) b75 b11 b15
  exact u4x4 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33) (neg2 b35)

theorem d11588 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 27 ∨ v 59 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b63 : v 63 := u10x0 (d11576 v h) (neg2 b64) b27 b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b32 : ¬ v 32 := u10x0 (d11581 v h) (neg2 b64) b27 b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b24 : ¬ v 24 := u11x0 (d11582 v h) b32 (neg2 b64) b27 (neg2 b58) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b13 : ¬ v 13 := u11x0 (d11587 v h) b24 b32 (neg2 b63) (neg2 b64) b27 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b23 : v 23 := u13x1 (d11586 v h) b13 b32 (neg2 b63) (neg2 b64) b27 (neg2 b58) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b18 : ¬ v 18 := u4x0 h.g5.c488 (neg2 b23) (neg2 b58) (neg2 b63)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b39 : v 39 := u15x1 (d11583 v h) b18 b13 b32 (neg2 b63) (neg2 b64) b27 (neg2 b58) b62 (neg2 b1) b40 b57 (neg2 b76) b73 (neg2 b33)
  have b31 : v 31 := u5x3 h.g14.c1688 b27 b73 b74 b32
  exact u4x4 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33) (neg2 b39)

theorem d11589 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 74 ∨ ¬ v 63 ∨ v 64 ∨ v 27 ∨ v 59 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b34 : ¬ v 34 := u4x0 h.g8.c684 (neg2 b39) (neg2 b58) (neg2 b63)
  have b32 : v 32 := u5x4 h.g14.c1688 b27 b73 b74 b31
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b49 : ¬ v 49 := u8x0 (d11575 v h) (neg2 b39) (neg2 b32) b59 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b78 : v 78 := u10x1 (d11577 v h) (neg2 b39) b31 (neg2 b32) b27 b59 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b56 : v 56 := u5x3 h.g44.c6135 b15 b40 b153 b64
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b50 : ¬ v 50 := u4x2 h.g6.c573 (neg2 b26) (neg2 b32) (neg2 b56)
  have b225 : ¬ v 225 := u4x1 (d10029 v h) b50 b49 b2
  exact u5x5 h.g34.c4426 b2 b34 b153 b50 b225

theorem d11590 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 74 ∨ v 27 ∨ v 59 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b64 : ¬ v 64 := u9x0 (d11588 v h) b27 b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b39 : ¬ v 39 := u11x0 (d11589 v h) b74 (neg2 b63) b64 b27 b59 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1932 b73 b74 b39 b40
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b189 : v 189 := u5x3 h.g44.c6129 b15 b40 b153 b64
  have b56 : v 56 := u5x3 h.g44.c6135 b15 b40 b153 b64
  have b13 : v 13 := u5x3 h.g9.c875 b5 b73 b74 b15
  have b17 : v 17 := u4x1 (d7998 v h) (neg2 b189) b57 b163
  have b49 : ¬ v 49 := u4x2 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b56)
  have b31 : ¬ v 31 := u4x3 h.g0.c62 (neg2 b1) (neg2 b13) (neg2 b25)
  have b26 : v 26 := u12x1 (d11578 v h) (neg2 b17) b31 (neg2 b32) b27 b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b50 : ¬ v 50 := u4x2 h.g6.c573 (neg2 b26) (neg2 b32) (neg2 b56)
  have b225 : ¬ v 225 := u4x1 (d10029 v h) b50 b49 b2
  exact u5x5 h.g34.c4426 b2 b34 b153 b50 b225

theorem d11591 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 68 ∨ v 13 ∨ ¬ v 61 ∨ v 67 ∨ v 39 ∨ ¬ v 63 ∨ v 153 ∨ ¬ v 58 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b55 : ¬ v 55 := u4x1 h.g9.c780 (neg2 b53) (neg2 b61) (neg2 b63)
  have b50 : ¬ v 50 := u4x0 h.g9.c766 (neg2 b53) (neg2 b58) (neg2 b61)
  have b225 : v 225 := u5x4 h.g43.c5808 b13 b39 b153 b55
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d11592 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 27 ∨ v 59 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b64 : ¬ v 64 := u9x0 (d11588 v h) b27 b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b39 : ¬ v 39 := u11x0 (d11589 v h) b74 (neg2 b63) b64 b27 b59 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1932 b73 b74 b39 b40
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b61 : v 61 := u5x1 h.g20.c2811 b57 b62 b67 b64
  have b32 : ¬ v 32 := u10x0 (d11590 v h) b74 b27 b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b31 : v 31 := u5x3 h.g14.c1688 b27 b73 b74 b32
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b15 : v 15 := u5x4 h.g9.c875 b5 b73 b74 b13
  have b68 : ¬ v 68 := u4x3 (d7878 v h) b74 b13 b5
  have b49 : v 49 := u10x0 (d11591 v h) b68 b13 (neg2 b61) b67 b39 (neg2 b63) b153 (neg2 b58) b2
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  exact u5x5 h.g19.c2582 b51 b73 b74 b55 b56

theorem d11593 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 272 ∨ ¬ v 49 ∨ ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 63 ∨ v 271 ∨ v 59 ∨ ¬ v 1 ∨ v 57 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b269 : ¬ v 269 := u4x1 (d9776 v h) (neg2 b136) (neg2 b25) (neg2 b1)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g1.c88 (neg2 b1) (neg2 b9) (neg2 b33)
  have b61 : ¬ v 61 := u4x2 h.g2.c192 (neg2 b9) (neg2 b13) (neg2 b63)
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u5x2 h.g41.c5403 b29 b37 b53 b61
  have b45 : v 45 := u5x2 h.g41.c5394 b29 (neg2 b136) b53 b61
  have b21 : v 21 := u5x0 h.g41.c5322 b37 b163 b53 b61
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b60 : v 60 := u9x0 (d9087 v h) (neg2 b168) b382 b354 b326 b93 b356 b328 b384
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g5.c430 (neg2 b18) (neg2 b21) (neg2 b45)
  have b17 : ¬ v 17 := u4x2 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b21)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b14 : ¬ v 14 := u4x1 h.g4.c357 (neg2 b8) (neg2 b60) (neg2 b63)
  have b189 : ¬ v 189 := u4x2 (d8016 v h) b41 b57 b17
  have b230 : v 230 := u5x4 h.g43.c5907 b14 b39 b47 b55
  exact u5x5 h.g35.c4439 b2 b34 b42 b189 (neg2 b230)

theorem d11594 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 49 ∨ ¬ v 74 ∨ v 223 ∨ v 153 ∨ v 2 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b225 : v 225 := u5x4 h.g34.c4426 b2 b34 b153 b50
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d11595 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 74 ∨ v 223 ∨ ¬ v 63 ∨ v 27 ∨ v 59 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b13 : v 13 := u6x1 (d11585 v h) (neg2 b74) b215 b179 b251 b23
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b235 : v 235 := u5x4 h.g43.c5970 b23 b39 b163 b55
  have b272 : ¬ v 272 := u3x0 h.g46.c6523 (neg2 b235) b27
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b136 : ¬ v 136 := u12x0 (d11593 v h) b272 (neg2 b49) (neg2 b13) (neg2 b18) (neg2 b63) b271 b59 (neg2 b1) b57 (neg2 b25) (neg2 b33)
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b26 : ¬ v 26 := u9x0 (d11594 v h) (neg2 b49) (neg2 b74) b223 b153 b2 b73 (neg2 b25) (neg2 b33)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b77 : ¬ v 77 := u5x0 h.g47.c6660 b285 b286 b287 b288
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b36 : v 36 := u5x0 h.g16.c2013 b77 b78 b39 b40
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  exact u4x4 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33) (neg2 b36)

theorem d11596 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 59 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b64 : ¬ v 64 := u9x0 (d11588 v h) b27 b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b95 : ¬ v 95 := u5x3 h.g21.c2922 b59 b73 b62 b64
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b74 : v 74 := u9x0 (d11592 v h) b27 b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b13 : v 13 := u6x1 (d11585 v h) (neg2 b74) b215 b179 b251 b23
  have b31 : ¬ v 31 := u4x3 h.g0.c62 (neg2 b1) (neg2 b13) (neg2 b25)
  have b49 : ¬ v 49 := u11x0 (d11595 v h) (neg2 b74) b223 (neg2 b63) b27 b59 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b17 : v 17 := u4x3 (d8001 v h) b49 b57 b163
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b38 : v 38 := u10x3 (d11566 v h) (neg2 b74) b195 (neg2 b17) b251 (neg2 b1) b40 (neg2 b76) b73 (neg2 b33)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b32 : ¬ v 32 := u12x3 (d11578 v h) (neg2 b17) b26 b31 b27 b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  exact u5x5 h.g15.c1706 b27 b73 b30 b31 b32

theorem d11597 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b27 : v 27 := u8x0 (d11596 v h) b59 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  exact u6x6 (d11478 v h) (neg2 b1) b153 (neg2 b27) b59 b35 (neg2 b25)

theorem d11598 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 43 ∨ ¬ v 41 ∨ v 155 ∨ v 265 ∨ v 198 ∨ v 195 ∨ v 159 ∨ v 19 ∨ v 35 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b75 : ¬ v 75 := u3x1 h.g28.c3742 (neg2 b197) b19
  have b87 : ¬ v 87 := u3x1 h.g28.c3745 (neg2 b197) b43
  have b38 : v 38 := u5x2 h.g16.c1944 b35 b73 b75 b40
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  exact u5x5 h.g18.c2268 b43 b73 b46 b75 (neg2 b88)

theorem d11599 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 27 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u7x0 (d11410 v h) (neg2 b70) b198 b19 b195 (neg2 b199) b105
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b41 : v 41 := u5x2 (d10718 v h) (neg2 b225) b4 b3 b2
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b74 : ¬ v 74 := u14x0 (d11598 v h) b43 (neg2 b41) b155 b265 b198 b195 b159 b19 b35 (neg2 b1) b40 b73 (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1932 b35 b73 b74 b40
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b15 : v 15 := u5x4 h.g9.c875 b5 b73 b74 b13
  have b48 : v 48 := u5x4 h.g18.c2257 b43 b73 b74 b47
  exact u4x4 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41) (neg2 b48)

theorem d11600 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 189 ∨ v 153 ∨ v 62 ∨ ¬ v 1 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  exact u5x5 h.g41.c5479 b11 b38 b153 b189 b62

theorem d11601 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u7x0 (d11597 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b6 : v 6 := u7x0 (d11410 v h) (neg2 b70) b198 b19 b195 (neg2 b199) b105
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b4 : v 4 := u7x0 (d11599 v h) (neg2 b27) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b26 : ¬ v 26 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b27)
  have b58 : ¬ v 58 := u4x2 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b59)
  have b41 : v 41 := u6x3 (d10728 v h) (neg2 b225) (neg2 b6) (neg2 b4) b3 (neg2 b199)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b30 : ¬ v 30 := u7x0 (d11600 v h) b189 b153 b62 (neg2 b1) (neg2 b25) (neg2 b33)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b74 : ¬ v 74 := u14x0 (d11598 v h) b43 (neg2 b41) b155 b265 b198 b195 b159 b19 b35 (neg2 b1) b40 b73 (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1932 b35 b73 b74 b40
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b32 : v 32 := u5x4 h.g14.c1625 b26 b69 b30 b31
  have b15 : v 15 := u5x4 h.g9.c875 b5 b73 b74 b13
  exact u4x4 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25) (neg2 b32)

theorem d11602 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ v 38 ∨ ¬ v 11 ∨ ¬ v 225 ∨ v 30 ∨ v 62 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : v 306 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b54 : v 54 := u5x3 h.g42.c5737 b30 b38 (neg2 b176) b62
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b50 : ¬ v 50 := u4x2 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b54)
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d11603 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 224 ∨ v 15 ∨ v 30 ∨ v 3 ∨ ¬ v 59 ∨ v 62 ∨ ¬ v 1 ∨ v 57 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b71 : ¬ v 71 := u3x1 h.g30.c3907 (neg2 b223) b3
  have b11 : v 11 := u4x3 (d7864 v h) b71 b2 b15
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b306 : ¬ v 306 := u7x0 (d11602 v h) b38 (neg2 b11) (neg2 b225) b30 b62 (neg2 b1)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b6 : v 6 := u3x2 h.g48.c6813 (neg2 b307) (neg2 b199)
  have b356 : ¬ v 356 := u3x0 h.g53.c7222 (neg2 b212) b62
  have b168 : v 168 := u5x2 h.g42.c5725 b30 b38 (neg2 b212) b62
  have b355 : v 355 := u4x2 h.g53.c7224 (neg2 b95) b354 b356
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b60 : v 60 := u3x2 h.g53.c7212 (neg2 b355) (neg2 b168)
  exact u4x4 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59) (neg2 b60)

theorem d11604 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 31 ∨ v 26 ∨ v 3 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b27 : ¬ v 27 := u7x0 (d11601 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b59 : v 59 := u7x0 (d11597 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b225 : ¬ v 225 := u10x0 (d11603 v h) b224 b15 b30 b3 (neg2 b59) b62 (neg2 b1) b57 (neg2 b33)
  have b189 : v 189 := u5x3 h.g44.c6127 b15 b40 b153 b225
  have b56 : v 56 := u5x3 h.g44.c6133 b15 b40 b153 b225
  have b41 : v 41 := u4x2 (d7989 v h) b3 b57 (neg2 b189)
  have b49 : ¬ v 49 := u4x2 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b56)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b71 : ¬ v 71 := u3x1 h.g28.c3675 (neg2 b187) b3
  have b11 : v 11 := u4x3 (d7864 v h) b71 b2 b15
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b34 : v 34 := u5x0 h.g15.c1863 b69 b38 b71 b40
  have b42 : v 42 := u5x0 h.g17.c2188 b69 b46 b71 b48
  exact u4x4 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41) (neg2 b42)

theorem d11605 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 58 ∨ v 38 ∨ v 69 ∨ ¬ v 59 ∨ v 40 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u5x0 h.g16.c1950 b73 b38 b39 b40
  have b34 : v 34 := u5x0 h.g15.c1869 b69 b38 b39 b40
  exact u4x4 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58) (neg2 b59)

theorem d11606 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 3 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b59 : v 59 := u7x0 (d11597 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b189 : v 189 := u7x1 (d11600 v h) (neg2 b30) b153 b62 (neg2 b1) (neg2 b25) (neg2 b33)
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b41 : v 41 := u4x2 (d7989 v h) b3 b57 (neg2 b189)
  have b58 : v 58 := u6x0 (d9168 v h) b356 b328 b384 b57 (neg2 b158)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b39 : v 39 := u7x0 (d11605 v h) (neg2 b58) b38 b69 (neg2 b59) b40 b73
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b15 : v 15 := u4x2 (d7870 v h) b11 b13 b2
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b43 : v 43 := u5x0 h.g18.c2275 b73 b46 b47 b48
  have b42 : v 42 := u5x0 h.g17.c2194 b69 b46 b47 b48
  exact u4x4 h.g8.c736 (neg2 b42) (neg2 b43) (neg2 b58) (neg2 b59)

theorem d11607 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 13 ∨ v 39 ∨ v 30 ∨ v 3 ∨ ¬ v 59 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 57 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : ¬ v 58 := u7x1 (d11605 v h) b39 b38 b69 (neg2 b59) b40 b73
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b225 : v 225 := u5x4 h.g42.c5802 b13 b39 b153 b189
  have b11 : v 11 := u5x0 h.g41.c5479 b38 b153 b189 b62
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b306 : ¬ v 306 := u7x0 (d11602 v h) b38 (neg2 b11) (neg2 b225) b30 b62 (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : ¬ v 212 := u5x3 h.g42.c5743 b30 b38 b46 b62
  exact u2x2 h.g48.c6810 (neg2 b307) b212

theorem d11608 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 3 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b30 : ¬ v 30 := u8x0 (d11606 v h) b3 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b59 : v 59 := u7x0 (d11597 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b31 : v 31 := u10x1 (d11604 v h) b30 b26 b3 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b38 : v 38 := u11x0 (d11607 v h) b13 b39 b30 b3 (neg2 b59) b62 (neg2 b1) b40 b57 b73
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b72 : v 72 := u7x1 (d11119 v h) (neg2 b1) b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b15 : v 15 := u4x2 (d7870 v h) b11 b13 b2
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b32 : ¬ v 32 := u4x3 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25)
  have b71 : v 71 := u5x3 h.g14.c1619 b26 b69 b30 b32
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : v 189 := u5x3 h.g42.c5802 b13 b39 b153 b225
  have b55 : v 55 := u5x3 h.g43.c5808 b13 b39 b153 b225
  have b185 : v 185 := u5x1 h.g28.c3689 (neg2 b189) b186 b187 b188
  have b49 : ¬ v 49 := u4x2 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b55)
  have b89 : v 89 := u2x1 h.g28.c3657 (neg2 b185)
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d11609 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 31 ∨ ¬ v 15 ∨ ¬ v 38 ∨ ¬ v 26 ∨ v 69 ∨ ¬ v 1 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  exact u5x5 h.g17.c2194 b42 b69 b46 b47 b48

theorem d11610 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 38 ∨ ¬ v 26 ∨ v 30 ∨ v 3 ∨ v 27 ∨ ¬ v 1 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b32 : ¬ v 32 := u4x3 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25)
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  have b41 : ¬ v 41 := u9x0 (d11609 v h) (neg2 b31) (neg2 b15) (neg2 b38) (neg2 b26) b69 (neg2 b1) (neg2 b25) (neg2 b33)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  exact u5x5 h.g19.c2519 b50 b69 b54 b55 b56

theorem d11611 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 32 ∨ ¬ v 13 ∨ ¬ v 38 ∨ ¬ v 26 ∨ v 69 ∨ ¬ v 1 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  exact u5x5 h.g19.c2519 b50 b69 b54 b55 b56

theorem d11612 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 26 ∨ v 30 ∨ v 3 ∨ v 27 ∨ ¬ v 1 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b15 : ¬ v 15 := u10x0 (d11610 v h) (neg2 b38) (neg2 b26) b30 b3 b27 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b13 : v 13 := u4x1 (d7870 v h) b11 b15 b2
  have b31 : ¬ v 31 := u4x3 h.g0.c62 (neg2 b1) (neg2 b13) (neg2 b25)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b49 : ¬ v 49 := u9x0 (d11611 v h) (neg2 b32) (neg2 b13) (neg2 b38) (neg2 b26) b69 (neg2 b1) (neg2 b25) (neg2 b33)
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  exact u5x5 h.g17.c2194 b42 b69 b46 b47 b48

theorem d11613 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 32 ∨ ¬ v 39 ∨ ¬ v 26 ∨ v 69 ∨ ¬ v 1 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b11 : v 11 := u4x0 (d7870 v h) b13 b15 b2
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g17.c2194 b42 b69 b46 b47 b48

theorem d11614 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u7x0 (d11601 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b59 : v 59 := u7x0 (d11597 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b30 : ¬ v 30 := u8x0 (d11606 v h) b3 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b26 : v 26 := u8x0 (d11608 v h) b3 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b38 : ¬ v 38 := u9x0 (d11612 v h) (neg2 b26) b30 b3 b27 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u5x3 h.g15.c1869 b34 b69 b38 b40
  have b83 : ¬ v 83 := u5x3 h.g15.c1866 b34 b69 b38 b40
  have b71 : v 71 := u5x3 h.g15.c1863 b34 b69 b38 b40
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b11 : v 11 := u4x0 (d7870 v h) b13 b15 b2
  have b41 : ¬ v 41 := u8x0 (d11613 v h) (neg2 b32) (neg2 b39) (neg2 b26) b69 (neg2 b1) (neg2 b25) (neg2 b33)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b189 : ¬ v 189 := u5x3 h.g33.c4145 b3 b122 b41 b57
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b74 : ¬ v 74 := u9x2 (d11594 v h) (neg2 b26) (neg2 b49) b223 b153 b2 b73 (neg2 b25) (neg2 b33)
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b51 : ¬ v 51 := u10x1 (d11240 v h) (neg2 b59) b55 b54 (neg2 b58) b189 (neg2 b49) b115 b3 (neg2 b33)
  exact u5x5 h.g19.c2582 b51 b73 b74 b55 b56

theorem d11615 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 184 ∨ v 254 ∨ v 218 ∨ v 148 ∨ v 217 ∨ v 16 ∨ v 253 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b255 : ¬ v 255 := u3x0 h.g33.c4114 (neg2 b71) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3882 (neg2 b71) b16
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d11616 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 69 ∨ v 38 ∨ v 30 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u7x0 (d11614 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u7x0 (d11601 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b80 : ¬ v 80 := u5x4 h.g15.c1705 b27 b73 b30 b31
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b71 : ¬ v 71 := u8x0 (d11615 v h) b184 b254 b218 b148 b217 b16 b253
  have b34 : v 34 := u5x0 h.g15.c1863 b69 b38 b71 b40
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b37 : v 37 := u5x1 h.g17.c2079 b36 b38 b79 b40
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  exact u4x4 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33) (neg2 b37)

theorem d11617 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 38 ∨ v 30 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : v 3 := u7x0 (d11614 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b59 : v 59 := u7x0 (d11597 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b31 : v 31 := u10x0 (d11616 v h) b69 b38 b30 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b35 : v 35 := u5x0 h.g16.c1950 b73 b38 b39 b40
  have b58 : ¬ v 58 := u7x1 (d11605 v h) b39 b38 b69 (neg2 b59) b40 b73
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b72 : ¬ v 72 := u5x4 h.g10.c1127 b6 b73 (neg2 b70) b14
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b71 : v 71 := u5x3 h.g20.c2836 b58 b69 b62 b72
  exact u3x3 h.g22.c3145 (neg2 b107) (neg2 b71) b6

theorem d11618 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 71 ∨ ¬ v 70 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d11619 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 38 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u7x0 (d11614 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u7x0 (d11601 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b39 : v 39 := u5x3 h.g16.c1950 b35 b73 b38 b40
  have b75 : v 75 := u5x3 h.g16.c1944 b35 b73 b38 b40
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b74 : v 74 := u8x0 (d11411 v h) b5 b13 (neg2 b1) b31 b27 b73 (neg2 b25)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  exact u3x3 h.g28.c3734 (neg2 b196) (neg2 b74) b19

theorem d11620 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 6 ∨ v 30 ∨ ¬ v 3 ∨ v 27 ∨ ¬ v 70 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b16 : v 16 := u5x4 h.g10.c1128 b6 b73 (neg2 b70) b14
  exact u4x4 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25) (neg2 b32)

theorem d11621 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 38 ∨ v 30 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b27 : ¬ v 27 := u7x0 (d11601 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b3 : v 3 := u7x0 (d11614 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u8x0 (d11619 v h) b38 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u9x0 (d11620 v h) b6 b30 (neg2 b3) b27 (neg2 b70) b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1950 b73 b38 b39 b40
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b69 : v 69 := u9x0 (d11617 v h) b38 b30 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b80 : ¬ v 80 := u5x4 h.g15.c1705 b27 b73 b30 b31
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b14 : v 14 := u5x3 h.g10.c1128 b6 b73 (neg2 b70) b16
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b78 : v 78 := u4x1 (d7900 v h) b79 b15 b7
  have b81 : ¬ v 81 := u5x1 h.g17.c2052 b36 b38 b79 b40
  have b74 : v 74 := u8x0 (d11411 v h) b5 b13 (neg2 b1) b31 b27 b73 (neg2 b25)
  have b17 : ¬ v 17 := u6x1 (d11500 v h) (neg2 b78) b27 (neg2 b74) b105 (neg2 b25)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  exact u5x5 (d11505 v h) b17 (neg2 b75) b113 (neg2 b74) (neg2 b76)

theorem d11622 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 30 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u7x0 (d11614 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u7x0 (d11601 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b59 : v 59 := u7x0 (d11597 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b69 : v 69 := u9x0 (d11617 v h) b38 b30 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u8x0 (d11619 v h) b38 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b39 : ¬ v 39 := u9x0 (d11620 v h) b6 b30 (neg2 b3) b27 (neg2 b70) b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u5x0 h.g16.c1950 b73 b38 b39 b40
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b31 : v 31 := u9x0 (d11621 v h) b38 b30 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b16 : v 16 := u5x4 h.g10.c1128 b6 b73 (neg2 b70) b14
  have b68 : ¬ v 68 := u6x0 (d8401 v h) b214 b180 b250 b13 b249
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b61 : v 61 := u5x1 h.g20.c2809 b57 b62 b67 b68
  have b74 : v 74 := u5x2 h.g9.c875 b5 b73 b13 b15
  have b37 : ¬ v 37 := u4x1 h.g8.c687 (neg2 b35) (neg2 b59) (neg2 b61)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b34 : v 34 := u5x0 h.g16.c1923 b37 b38 b39 b40
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b34) (neg2 b35)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  exact u7x7 (d11410 v h) b6 (neg2 b70) b198 b19 b195 (neg2 b199) b105

theorem d11623 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 11 ∨ v 30 ∨ ¬ v 3 ∨ v 27 ∨ ¬ v 1 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b72 : v 72 := u4x0 (d7862 v h) b71 b2 b11
  have b32 : ¬ v 32 := u4x3 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25)
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d11624 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 19 ∨ v 195 ∨ v 35 ∨ v 27 ∨ ¬ v 1 ∨ v 40 ∨ ¬ v 76 ∨ v 73 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : v 74 := u5x2 h.g16.c1932 b35 b73 b39 b40
  have b197 : ¬ v 197 := u9x0 (d11413 v h) b19 (neg2 b1) b39 b27 b35 (neg2 b76) b105 (neg2 b33)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d11625 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u7x0 (d11614 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u7x0 (d11601 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b38 : v 38 := u8x0 (d11622 v h) b30 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b6 : v 6 := u8x0 (d11623 v h) b11 b30 (neg2 b3) b27 (neg2 b1) b73 (neg2 b25)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b39 : v 39 := u10x0 (d11624 v h) b19 b195 b35 b27 (neg2 b1) b40 (neg2 b76) b73 (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b15 : v 15 := u4x2 (d7870 v h) b11 b13 b2
  exact u4x4 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25) (neg2 b32)

theorem d11626 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b3 : v 3 := u7x0 (d11614 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u7x0 (d11625 v h) b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b6 : ¬ v 6 := u8x0 (d11619 v h) b38 b62 (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b72 : v 72 := u5x1 (d11265 v h) (neg2 b1) (neg2 b30) b71 (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b246 : v 246 := u4x2 h.g32.c4070 (neg2 b248) b245 b247
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b22 : v 22 := u3x2 h.g32.c4057 (neg2 b246) (neg2 b75)
  have b35 : v 35 := u5x0 h.g16.c1950 b73 b38 b39 b40
  have b17 : ¬ v 17 := u4x0 h.g4.c369 (neg2 b22) (neg2 b25) (neg2 b30)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  exact u4x4 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49) (neg2 b51)

theorem d11627 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 35 ∨ v 5 ∨ v 6 ∨ ¬ v 1 ∨ v 57 ∨ v 105 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : ¬ v 198 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b49 : ¬ v 49 := u4x2 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b51)
  have b17 : ¬ v 17 := u4x0 h.g4.c394 (neg2 b19) (neg2 b33) (neg2 b35)
  exact u5x5 h.g33.c4211 b17 b127 b163 b49 b57

theorem d11628 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 5 ∨ v 6 ∨ ¬ v 1 ∨ v 57 ∨ ¬ v 76 ∨ v 105 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b198 : v 198 := u8x0 (d11627 v h) (neg2 b35) b5 b6 (neg2 b1) b57 b105 (neg2 b33)
  have b19 : v 19 := u3x2 h.g29.c3750 (neg2 b198) (neg2 b76)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b17 : ¬ v 17 := u4x0 h.g4.c394 (neg2 b19) (neg2 b33) (neg2 b35)
  have b59 : ¬ v 59 := u7x5 (d8426 v h) b68 b57 b66 b17 b67 (neg2 b19)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b43)
  exact u7x7 (d8699 v h) b68 b67 b66 b41 b17 (neg2 b43) (neg2 b19)

theorem d11629 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 6 ∨ ¬ v 1 ∨ v 57 ∨ ¬ v 76 ∨ v 105 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b35 : ¬ v 35 := u8x0 (d11628 v h) b5 b6 (neg2 b1) b57 (neg2 b76) b105 (neg2 b33)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  exact u7x7 (d11410 v h) b6 (neg2 b70) b198 b19 b195 (neg2 b199) b105

theorem d11630 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 6 ∨ ¬ v 3 ∨ ¬ v 1 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b5 : v 5 := u7x0 (d11629 v h) b6 (neg2 b1) b57 (neg2 b76) b105 (neg2 b33)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b30 : v 30 := u9x2 (d11620 v h) (neg2 b39) b6 (neg2 b3) b27 (neg2 b70) b73 (neg2 b25) (neg2 b33)
  have b72 : ¬ v 72 := u5x4 h.g10.c1127 b6 b73 (neg2 b70) b14
  exact u5x5 (d11265 v h) (neg2 b1) b72 (neg2 b30) b71 (neg2 b25)

theorem d11631 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 3 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b5 : v 5 := u7x0 (d11629 v h) b6 (neg2 b1) b57 (neg2 b76) b105 (neg2 b33)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b39 : ¬ v 39 := u7x0 (d11630 v h) b6 (neg2 b3) (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u5x2 h.g16.c1950 b35 b73 b39 b40
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  exact u8x8 (d11623 v h) b6 b11 b30 (neg2 b3) b27 (neg2 b1) b73 (neg2 b25)

theorem d11632 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b6 : v 6 := u7x0 (d11631 v h) (neg2 b3) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b39 : v 39 := u10x0 (d11624 v h) b19 b195 b35 b27 (neg2 b1) b40 (neg2 b76) b73 (neg2 b33)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b74 : v 74 := u8x0 (d11411 v h) b5 b13 (neg2 b1) b31 b27 b73 (neg2 b25)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x1 h.g45.c6444 (neg2 b262) b14
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b75 : ¬ v 75 := u3x1 h.g28.c3742 (neg2 b197) b19
  have b353 : v 353 := u4x3 h.g53.c7199 (neg2 b91) b351 b352
  have b38 : v 38 := u5x2 h.g16.c1944 b35 b73 b75 b40
  have b252 : v 252 := u2x1 h.g53.c7191 (neg2 b353)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b251 : v 251 := u4x3 h.g33.c4095 (neg2 b252) b249 b250
  have b72 : v 72 := u4x0 (d7868 v h) b13 b11 b2
  exact u3x3 h.g32.c4089 (neg2 b251) (neg2 b72) b14

theorem d11633 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 27 ∨ ¬ v 39 ∨ ¬ v 1 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b15 : v 15 := u4x2 (d7870 v h) b11 b13 b2
  exact u4x4 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25) (neg2 b32)

theorem d11634 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 195 ∨ ¬ v 74 ∨ ¬ v 75 ∨ ¬ v 199 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d11635 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 115 ∨ ¬ v 75 ∨ v 27 ∨ v 13 ∨ v 31 ∨ v 35 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 1 ∨ ¬ v 76 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b15 : v 15 := u4x2 (d7870 v h) b11 b13 b2
  have b68 : ¬ v 68 := u4x2 (d7869 v h) b11 b13 b2
  have b72 : v 72 := u4x0 (d7868 v h) b13 b11 b2
  have b32 : ¬ v 32 := u4x3 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b74 : v 74 := u5x2 h.g14.c1688 b27 b73 b31 b32
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b195 : ¬ v 195 := u3x0 h.g28.c3728 (neg2 b81) b35
  have b19 : v 19 := u6x0 (d11634 v h) b195 (neg2 b74) (neg2 b75) (neg2 b199) (neg2 b76)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b67 : v 67 := u5x3 h.g10.c1093 b3 b10 (neg2 b70) b68
  exact u3x3 h.g25.c3475 (neg2 b156) (neg2 b67) b2

theorem d11636 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ v 27 ∨ ¬ v 39 ∨ v 35 ∨ v 3 ∨ ¬ v 62 ∨ ¬ v 1 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b59 : ¬ v 59 := u4x2 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b62)
  have b43 : v 43 := u5x2 h.g38.c4849 b27 b35 (neg2 b199) b59
  have b49 : ¬ v 49 := u8x0 (d11575 v h) (neg2 b39) (neg2 b32) b59 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  exact u4x4 (d7992 v h) b3 b57 b41 b49

theorem d11637 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 39 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b3 : ¬ v 3 := u6x0 (d11632 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b62 : v 62 := u6x0 (d11626 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b38 : ¬ v 38 := u7x0 (d11633 v h) b27 (neg2 b39) (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1947 b35 b73 b38 b40
  have b75 : v 75 := u5x3 h.g16.c1944 b35 b73 b38 b40
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b11 : v 11 := u13x0 (d11635 v h) b115 (neg2 b75) b27 b13 b31 b35 (neg2 b6) b3 (neg2 b1) (neg2 b76) b73 (neg2 b25)
  have b5 : ¬ v 5 := u11x0 (d11636 v h) (neg2 b11) b27 (neg2 b39) b35 b3 (neg2 b62) (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b74 : v 74 := u8x0 (d11411 v h) b5 b13 (neg2 b1) b31 b27 b73 (neg2 b25)
  exact u6x6 (d11634 v h) b19 b195 (neg2 b74) (neg2 b75) (neg2 b199) (neg2 b76)

theorem d11638 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b3 : ¬ v 3 := u6x0 (d11632 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b62 : v 62 := u6x0 (d11626 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b27 : v 27 := u9x0 (d11637 v h) (neg2 b39) b35 (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b4 : v 4 := u7x0 (d11599 v h) (neg2 b27) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b59 : v 59 := u6x3 (d11478 v h) (neg2 b1) b153 (neg2 b27) b35 (neg2 b25)
  have b26 : ¬ v 26 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b27)
  have b58 : ¬ v 58 := u4x2 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b59)
  have b30 : ¬ v 30 := u4x1 h.g7.c604 (neg2 b27) (neg2 b59) (neg2 b62)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b32 : v 32 := u5x4 h.g14.c1625 b26 b69 b30 b31
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b64 : ¬ v 64 := u4x3 h.g7.c606 (neg2 b27) (neg2 b32) (neg2 b59)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  exact u5x5 h.g44.c6129 b15 b40 b153 b189 b64

theorem d11639 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : ¬ v 39 := u8x0 (d11638 v h) b35 (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u5x2 h.g16.c1950 b35 b73 b39 b40
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b74 : v 74 := u5x2 h.g16.c1932 b35 b73 b39 b40
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b3 : ¬ v 3 := u6x0 (d11632 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  have b4 : v 4 := u7x0 (d11599 v h) (neg2 b27) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b41 : v 41 := u6x3 (d10728 v h) (neg2 b225) (neg2 b6) (neg2 b4) b3 (neg2 b199)
  have b75 : ¬ v 75 := u6x3 (d11634 v h) b19 b195 (neg2 b74) (neg2 b199) (neg2 b76)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b15 : v 15 := u4x3 (d7891 v h) b75 b11 b5
  have b48 : v 48 := u5x4 h.g18.c2269 b43 b73 b46 b75
  exact u4x4 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41) (neg2 b48)

theorem d11640 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b39 : ¬ v 39 := u8x0 (d11638 v h) b35 (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u5x2 h.g16.c1950 b35 b73 b39 b40
  have b3 : ¬ v 3 := u6x0 (d11632 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b27 : ¬ v 27 := u8x0 (d11639 v h) b35 (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b26 : ¬ v 26 := u9x1 (d11612 v h) (neg2 b38) b30 b3 b27 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b62 : v 62 := u6x0 (d11626 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  have b79 : ¬ v 79 := u5x3 h.g15.c1703 b27 b73 b30 b32
  have b71 : v 71 := u5x3 h.g14.c1619 b26 b69 b30 b32
  have b72 : v 72 := u7x1 (d11119 v h) (neg2 b1) b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b10 : v 10 := u5x1 h.g10.c1097 b3 (neg2 b70) (neg2 b71) (neg2 b72)
  have b12 : v 12 := u9x6 (d11158 v h) (neg2 b72) b26 b115 b3 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b37 : ¬ v 37 := u4x2 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b38)
  have b59 : ¬ v 59 := u4x2 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b62)
  have b36 : v 36 := u5x0 h.g17.c2061 b37 b78 b79 b40
  have b168 : v 168 := u5x2 h.g38.c4831 b27 b35 (neg2 b199) b59
  have b8 : ¬ v 8 := u4x0 h.g3.c272 (neg2 b12) (neg2 b36) (neg2 b38)
  exact u3x3 h.g45.c6441 (neg2 b262) (neg2 b168) b8

theorem d11641 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 6 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b3 : ¬ v 3 := u6x0 (d11632 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b39 : ¬ v 39 := u8x0 (d11638 v h) b35 (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u5x2 h.g16.c1950 b35 b73 b39 b40
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b27 : ¬ v 27 := u8x0 (d11639 v h) b35 (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b26 : ¬ v 26 := u9x1 (d11612 v h) (neg2 b38) b30 b3 b27 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b32 : v 32 := u8x0 (d11640 v h) b35 (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b71 : v 71 := u5x3 h.g9.c806 b2 b69 b11 b15
  have b13 : v 13 := u4x1 (d7870 v h) b11 b15 b2
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b31 : ¬ v 31 := u4x3 h.g0.c62 (neg2 b1) (neg2 b13) (neg2 b25)
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : v 189 := u5x3 h.g44.c6127 b15 b40 b153 b225
  have b56 : v 56 := u5x3 h.g44.c6133 b15 b40 b153 b225
  have b185 : v 185 := u5x1 h.g28.c3689 (neg2 b189) b186 b187 b188
  have b49 : ¬ v 49 := u4x2 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b56)
  have b89 : v 89 := u2x1 h.g28.c3657 (neg2 b185)
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d11642 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 15 ∨ ¬ v 35 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 1 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c268 (neg2 b6) (neg2 b35) (neg2 b38)
  have b26 : ¬ v 26 := u9x1 (d11612 v h) (neg2 b38) b30 b3 b27 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b71 : v 71 := u5x3 h.g9.c806 b2 b69 b11 b15
  have b13 : v 13 := u4x1 (d7870 v h) b11 b15 b2
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b31 : ¬ v 31 := u4x3 h.g0.c62 (neg2 b1) (neg2 b13) (neg2 b25)
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d11643 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 72 ∨ ¬ v 32 ∨ v 15 ∨ v 153 ∨ v 186 ∨ v 222 ∨ v 3 ∨ v 40 ∨ v 221 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3675 (neg2 b71) b3
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : v 189 := u5x3 h.g44.c6127 b15 b40 b153 b225
  have b56 : v 56 := u5x3 h.g44.c6133 b15 b40 b153 b225
  have b185 : v 185 := u5x1 h.g28.c3689 (neg2 b189) b186 b187 b188
  have b49 : ¬ v 49 := u4x2 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b56)
  have b89 : v 89 := u2x1 h.g28.c3657 (neg2 b185)
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d11644 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 32 ∨ v 30 ∨ v 31 ∨ v 38 ∨ v 15 ∨ ¬ v 35 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 1 ∨ v 40 ∨ v 221 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b71 : ¬ v 71 := u11x0 (d11643 v h) (neg2 b72) (neg2 b32) b15 b153 b186 b222 b3 b40 b221 (neg2 b25)
  have b34 : v 34 := u5x0 h.g15.c1863 b69 b38 b71 b40
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b10 : v 10 := u5x1 h.g10.c1094 b3 (neg2 b70) b67 (neg2 b72)
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  exact u5x5 h.g17.c2079 b36 b37 b38 b79 b40

theorem d11645 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 31 ∨ v 15 ∨ ¬ v 6 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : ¬ v 3 := u6x0 (d11632 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b35 : v 35 := u7x0 (d11641 v h) (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u9x0 (d11642 v h) b15 (neg2 b35) (neg2 b6) b3 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b26 : v 26 := u14x0 (d11644 v h) (neg2 b32) b30 b31 b38 b15 (neg2 b35) (neg2 b6) b3 (neg2 b1) b40 b221 (neg2 b25) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b39 : v 39 := u5x3 h.g15.c1869 b34 b69 b38 b40
  have b71 : v 71 := u5x3 h.g15.c1863 b34 b69 b38 b40
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b41 : ¬ v 41 := u8x0 (d11613 v h) (neg2 b32) (neg2 b39) (neg2 b26) b69 (neg2 b1) (neg2 b25) (neg2 b33)
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b74 : v 74 := u5x2 h.g9.c875 b5 b73 b13 b15
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  exact u9x9 (d11594 v h) (neg2 b26) (neg2 b49) (neg2 b74) b223 b153 b2 b73 (neg2 b25) (neg2 b33)

theorem d11646 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 38 ∨ v 15 ∨ ¬ v 35 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 1 ∨ v 40 ∨ v 57 ∨ ¬ v 76 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b71 : v 71 := u5x3 h.g9.c806 b2 b69 b11 b15
  have b13 : v 13 := u4x1 (d7870 v h) b11 b15 b2
  have b67 : ¬ v 67 := u4x0 (d7867 v h) b2 b11 b15
  have b75 : v 75 := u4x0 (d7891 v h) b11 b5 b15
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b34 : v 34 := u5x0 h.g15.c1869 b69 b38 b39 b40
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b18 : v 18 := u3x2 h.g26.c3485 (neg2 b157) (neg2 b76)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b58 : ¬ v 58 := u4x2 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b61)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d11647 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 6 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u7x0 (d11641 v h) (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b3 : ¬ v 3 := u6x0 (d11632 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b38 : ¬ v 38 := u9x0 (d11642 v h) b15 (neg2 b35) (neg2 b6) b3 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b11 : v 11 := u11x0 (d11646 v h) b38 b15 (neg2 b35) (neg2 b6) b3 (neg2 b1) b40 b57 (neg2 b76) (neg2 b33)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b31 : v 31 := u9x1 (d11645 v h) b30 b15 (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b34 : v 34 := u5x0 h.g15.c1869 b69 b38 b39 b40
  have b74 : v 74 := u5x2 h.g9.c875 b5 b73 b13 b15
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b7 : v 7 := u4x1 (d7906 v h) b78 b15 b13
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b37 : v 37 := u5x1 h.g17.c2067 b36 b78 b39 b40
  have b67 : ¬ v 67 := u3x1 h.g28.c3740 (neg2 b197) b5
  have b21 : ¬ v 21 := u4x1 h.g4.c402 (neg2 b18) (neg2 b34) (neg2 b37)
  exact u5x5 h.g12.c1338 b17 b21 (neg2 b74) b67 (neg2 b76)

theorem d11648 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 39 ∨ v 79 ∨ v 30 ∨ v 32 ∨ ¬ v 35 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 1 ∨ v 40 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b34 : v 34 := u5x0 h.g15.c1869 b69 b38 b39 b40
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b71 : v 71 := u5x3 h.g14.c1619 b26 b69 b30 b32
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  exact u5x5 h.g17.c2085 b36 b37 b38 b39 b40

theorem d11649 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 6 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b15 : v 15 := u7x0 (d11647 v h) (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b32 : ¬ v 32 := u4x3 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25)
  have b35 : v 35 := u7x0 (d11641 v h) (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b3 : ¬ v 3 := u6x0 (d11632 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b31 : v 31 := u5x3 h.g15.c1706 b27 b73 b30 b32
  have b79 : ¬ v 79 := u5x3 h.g15.c1703 b27 b73 b30 b32
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b38 : v 38 := u12x0 (d11648 v h) b39 b79 b30 b32 (neg2 b35) (neg2 b6) b3 (neg2 b1) b40 (neg2 b25) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c268 (neg2 b6) (neg2 b35) (neg2 b38)
  have b26 : ¬ v 26 := u9x1 (d11612 v h) (neg2 b38) b30 b3 b27 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b72 : v 72 := u7x1 (d11119 v h) (neg2 b1) b69 (neg2 b31) (neg2 b38) (neg2 b25) (neg2 b33)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b71 : v 71 := u5x3 h.g14.c1619 b26 b69 b30 b32
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d11650 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 39 ∨ ¬ v 30 ∨ ¬ v 15 ∨ ¬ v 35 ∨ v 3 ∨ ¬ v 62 ∨ ¬ v 1 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b63 : ¬ v 63 := u4x3 h.g7.c614 (neg2 b30) (neg2 b31) (neg2 b62)
  have b13 : ¬ v 13 := u4x1 h.g0.c62 (neg2 b1) (neg2 b25) (neg2 b31)
  have b189 : v 189 := u5x3 h.g42.c5804 b13 b39 b153 b63
  have b41 : v 41 := u4x2 (d7989 v h) b3 b57 (neg2 b189)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  exact u5x5 h.g18.c2275 b43 b73 b46 b47 b48

theorem d11651 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 6 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : v 30 := u7x0 (d11649 v h) (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b15 : v 15 := u7x0 (d11647 v h) (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b32 : ¬ v 32 := u4x3 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25)
  have b35 : v 35 := u7x0 (d11641 v h) (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b5 : ¬ v 5 := u4x1 h.g1.c86 (neg2 b1) (neg2 b33) (neg2 b35)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b3 : ¬ v 3 := u6x0 (d11632 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b62 : v 62 := u6x0 (d11626 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b34 : v 34 := u5x0 h.g15.c1869 b69 b38 b39 b40
  have b31 : ¬ v 31 := u11x0 (d11650 v h) b39 (neg2 b30) (neg2 b15) (neg2 b35) b3 (neg2 b62) (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b74 : v 74 := u5x2 h.g14.c1688 b27 b73 b31 b32
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b75 : ¬ v 75 := u6x3 (d11634 v h) b19 b195 (neg2 b74) (neg2 b199) (neg2 b76)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b67 : ¬ v 67 := u3x1 h.g28.c3740 (neg2 b197) b5
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b58 : ¬ v 58 := u4x2 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b61)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d11652 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b35 : v 35 := u7x0 (d11641 v h) (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u7x0 (d11649 v h) (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b39 : v 39 := u7x0 (d11651 v h) (neg2 b6) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b72 : v 72 := u4x0 (d7868 v h) b13 b11 b2
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d11653 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b6 : ¬ v 6 := u6x0 (d11652 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b5 : v 5 := u7x0 (d11629 v h) b6 (neg2 b1) b57 (neg2 b76) b105 (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b3 : ¬ v 3 := u6x0 (d11632 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b1) (neg2 b25) (neg2 b30)
  have b72 : v 72 := u5x1 (d11265 v h) (neg2 b1) (neg2 b30) b71 (neg2 b25)
  have b39 : v 39 := u5x3 h.g16.c1950 b35 b73 b38 b40
  have b34 : v 34 := u5x0 h.g15.c1863 b69 b38 b71 b40
  have b15 : v 15 := u5x4 h.g9.c806 b2 b69 b11 b71
  have b68 : ¬ v 68 := u4x3 (d7863 v h) b71 b2 b11
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b32 : ¬ v 32 := u4x3 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b78 : ¬ v 78 := u5x2 h.g14.c1697 b27 b73 b31 b32
  have b74 : v 74 := u5x2 h.g14.c1688 b27 b73 b31 b32
  have b197 : v 197 := u5x1 (d11454 v h) (neg2 b113) b196 b198 b35
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b19 : v 19 := u3x2 h.g28.c3742 (neg2 b197) (neg2 b75)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b43 : v 43 := u8x5 (d11206 v h) (neg2 b113) b157 b155 b110 b26 (neg2 b158) (neg2 b33)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  exact u8x8 (d7778 v h) b67 b66 (neg2 b74) b41 b17 b68 (neg2 b43) (neg2 b19)

theorem d11654 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 30 ∨ ¬ v 5 ∨ v 71 ∨ v 3 ∨ ¬ v 62 ∨ ¬ v 1 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b11 : ¬ v 11 := u11x1 (d11636 v h) (neg2 b5) b27 (neg2 b39) b35 b3 (neg2 b62) (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b32 : v 32 := u5x4 h.g15.c1706 b27 b73 b30 b31
  have b15 : v 15 := u5x4 h.g9.c806 b2 b69 b11 b71
  exact u4x4 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25) (neg2 b32)

theorem d11655 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b62 : v 62 := u6x0 (d11626 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b3 : ¬ v 3 := u6x0 (d11632 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b6 : ¬ v 6 := u6x0 (d11652 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b5 : v 5 := u7x0 (d11629 v h) b6 (neg2 b1) b57 (neg2 b76) b105 (neg2 b33)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b30 : ¬ v 30 := u6x0 (d11653 v h) (neg2 b1) b40 b73 (neg2 b25) (neg2 b33)
  have b39 : ¬ v 39 := u10x0 (d11654 v h) b30 (neg2 b5) b71 b3 (neg2 b62) (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u5x2 h.g16.c1950 b35 b73 b39 b40
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b26 : ¬ v 26 := u9x1 (d11612 v h) (neg2 b38) b30 b3 b27 (neg2 b1) b73 (neg2 b25) (neg2 b33)
  have b15 : v 15 := u5x4 h.g9.c806 b2 b69 b11 b71
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  exact u4x4 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25) (neg2 b32)

theorem d11656 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 11 ∨ ¬ v 74 ∨ ¬ v 38 ∨ v 113 ∨ ¬ v 76 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  exact u7x7 (d11504 v h) b11 b210 b174 b246 b175 b211 b247

theorem d11657 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 22 ∨ v 12 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b262 : ¬ v 262 := u3x0 h.g45.c6443 (neg2 b176) b12
  have b266 : ¬ v 266 := u3x0 h.g45.c6476 (neg2 b176) b22
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  exact u2x2 h.g45.c6463 (neg2 b265) b127

theorem d11658 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 71 ∨ ¬ v 17 ∨ v 32 ∨ v 70 ∨ v 39 ∨ v 40 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b29 : v 29 := u5x1 h.g14.c1655 b26 b70 b71 b32
  have b37 : v 37 := u5x1 h.g16.c1905 b34 b70 b39 b40
  exact u4x4 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33) (neg2 b37)

theorem d11659 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 32 ∨ v 70 ∨ v 140 ∨ v 209 ∨ ¬ v 38 ∨ v 39 ∨ v 6 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b140 : ¬ v 140 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b71 : ¬ v 71 := u8x0 (d11143 v h) b140 b245 b209 b211 b247 b176 b12
  have b18 : ¬ v 18 := u9x0 (d11658 v h) b71 (neg2 b17) b32 b70 b39 b40 (neg2 b25) (neg2 b33)
  have b21 : v 21 := u5x1 h.g12.c1410 b18 b70 b71 (neg2 b76)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b34 : v 34 := u5x0 h.g16.c1905 b37 b70 b39 b40
  have b26 : v 26 := u5x0 h.g14.c1655 b29 b70 b71 b32
  exact u4x4 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d11660 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 27 ∨ ¬ v 16 ∨ ¬ v 3 ∨ v 75 ∨ ¬ v 38 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g3.c315 (neg2 b3) (neg2 b16) (neg2 b49)
  exact u5x5 h.g19.c2594 b51 b73 b54 b75 b56

theorem d11661 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 74 ∨ ¬ v 38 ∨ v 39 ∨ v 6 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b75 : ¬ v 75 := u7x0 (d11656 v h) b11 (neg2 b74) (neg2 b38) b113 (neg2 b76) (neg2 b33)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b16 : v 16 := u5x4 h.g10.c1131 b6 b73 b12 b75
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b27 : v 27 := u5x0 h.g14.c1700 b73 b30 b75 b32
  have b17 : ¬ v 17 := u12x0 (d11659 v h) b32 b70 b140 b209 (neg2 b38) b39 b6 b40 b73 (neg2 b25) (neg2 b33)
  have b49 : ¬ v 49 := u9x0 (d11660 v h) (neg2 b27) (neg2 b16) (neg2 b3) b75 (neg2 b38) b73 (neg2 b25) (neg2 b33)
  have b41 : v 41 := u4x0 (d8019 v h) b57 b49 b17
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  exact u5x5 h.g18.c2269 b43 b73 b46 b75 b48

theorem d11662 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 16 ∨ ¬ v 3 ∨ ¬ v 38 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  exact u5x5 h.g18.c2269 b43 b73 b46 b75 b48

theorem d11663 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 16 ∨ v 32 ∨ ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 38 ∨ v 39 ∨ v 6 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b72 : ¬ v 72 := u5x4 h.g10.c1130 b6 b73 b12 b75
  have b27 : v 27 := u5x0 h.g14.c1700 b73 b30 b75 b32
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b49 : ¬ v 49 := u9x0 (d11660 v h) (neg2 b27) (neg2 b16) (neg2 b3) b75 (neg2 b38) b73 (neg2 b25) (neg2 b33)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b137 : ¬ v 137 := u3x0 h.g24.c3352 (neg2 b69) b12
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b41 : ¬ v 41 := u9x0 (d11662 v h) (neg2 b27) b75 (neg2 b16) (neg2 b3) (neg2 b38) b73 (neg2 b25) (neg2 b33)
  have b17 : v 17 := u4x3 (d8019 v h) b41 b57 b49
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b140 : v 140 := u12x3 (d11659 v h) (neg2 b17) b32 b70 b209 (neg2 b38) b39 b6 b40 b73 (neg2 b25) (neg2 b33)
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b138 : v 138 := u4x2 h.g24.c3374 (neg2 b140) b137 b139
  have b83 : v 83 := u2x1 h.g24.c3358 (neg2 b138)
  have b71 : ¬ v 71 := u3x1 h.g24.c3360 (neg2 b138) b12
  exact u9x9 (d11075 v h) b72 b34 b70 b22 (neg2 b17) (neg2 b83) b71 (neg2 b25) (neg2 b33)

theorem d11664 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 235 ∨ v 19 ∨ v 248 ∨ v 176 ∨ v 24 ∨ v 22 ∨ ¬ v 75 ∨ ¬ v 11 ∨ ¬ v 74 ∨ v 40 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b15 : v 15 := u4x3 (d10805 v h) b24 (neg2 b74) (neg2 b75)
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b199 : ¬ v 199 := u6x4 (d11634 v h) b19 b195 (neg2 b74) (neg2 b75) (neg2 b76)
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b48 : v 48 := u5x2 h.g44.c6307 b24 b40 b199 b235
  have b140 : v 140 := u4x0 h.g41.c5422 b176 b212 b248
  have b46 : ¬ v 46 := u4x2 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b48)
  exact u5x5 h.g42.c5630 b22 (neg2 b140) b46 b199 b235

theorem d11665 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 32 ∨ ¬ v 3 ∨ ¬ v 74 ∨ ¬ v 38 ∨ v 39 ∨ v 6 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b11 : v 11 := u10x0 (d11661 v h) (neg2 b74) (neg2 b38) b39 b6 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b75 : v 75 := u13x0 (d11663 v h) (neg2 b16) b32 (neg2 b3) (neg2 b11) (neg2 b38) b39 b6 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b77 : ¬ v 77 := u10x0 (d11506 v h) b138 b210 b174 b246 b175 b211 b139 b247 b30
  have b20 : v 20 := u5x0 h.g13.c1449 b77 (neg2 b74) (neg2 b75) (neg2 b76)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b78 : v 78 := u5x2 h.g16.c2013 b36 b77 b39 b40
  have b27 : v 27 := u6x2 (d11500 v h) (neg2 b78) (neg2 b17) (neg2 b74) b105 (neg2 b25)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b232 : ¬ v 232 := u3x0 h.g31.c3966 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b89 : v 89 := u12x0 (d11664 v h) b235 b19 b248 b176 b24 b22 (neg2 b75) (neg2 b11) (neg2 b74) b40 (neg2 b76)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g3.c315 (neg2 b3) (neg2 b16) (neg2 b49)
  have b159 : ¬ v 159 := u3x0 h.g26.c3497 (neg2 b89) b51
  have b163 : v 163 := u5x2 h.g44.c6295 b24 b40 b56 b235
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d11666 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 3 ∨ v 124 ∨ v 119 ∨ v 114 ∨ ¬ v 74 ∨ ¬ v 38 ∨ v 39 ∨ v 6 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b16 : ¬ v 16 := u12x0 (d11665 v h) b32 (neg2 b3) (neg2 b74) (neg2 b38) b39 b6 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b14 : v 14 := u5x3 h.g10.c1137 b6 b73 b12 b16
  have b71 : ¬ v 71 := u5x3 h.g10.c1134 b6 b73 b12 b16
  have b75 : v 75 := u5x3 h.g10.c1131 b6 b73 b12 b16
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b27 : v 27 := u5x0 h.g15.c1706 b73 b30 b31 b32
  have b159 : v 159 := u17x11 (d11079 v h) (neg2 b17) b113 b124 b119 b114 (neg2 b74) b231 (neg2 b75) (neg2 b14) b71 (neg2 b38) (neg2 b3) (neg2 b27) b105 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u3x1 h.g26.c3493 (neg2 b159) b6
  have b18 : v 18 := u5x0 h.g12.c1365 b69 (neg2 b74) b71 (neg2 b76)
  have b26 : v 26 := u5x0 h.g14.c1619 b69 b30 b71 b32
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d11667 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 124 ∨ v 119 ∨ v 114 ∨ ¬ v 74 ∨ ¬ v 38 ∨ v 39 ∨ v 6 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b32 : v 32 := u14x0 (d11666 v h) (neg2 b3) b124 b119 b114 (neg2 b74) (neg2 b38) b39 b6 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b14 : v 14 := u5x3 h.g10.c1137 b6 b73 b12 b16
  have b71 : ¬ v 71 := u5x3 h.g10.c1134 b6 b73 b12 b16
  have b75 : v 75 := u5x3 h.g10.c1131 b6 b73 b12 b16
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b15 : v 15 := u4x3 (d10805 v h) b24 (neg2 b74) (neg2 b75)
  have b77 : ¬ v 77 := u10x0 (d11506 v h) b138 b210 b174 b246 b175 b211 b139 b247 b30
  have b78 : v 78 := u9x1 (d11507 v h) b77 b23 (neg2 b17) (neg2 b74) b40 b39 (neg2 b76) (neg2 b33)
  have b27 : v 27 := u6x2 (d11500 v h) (neg2 b78) (neg2 b17) (neg2 b74) b105 (neg2 b25)
  have b159 : v 159 := u17x11 (d11079 v h) (neg2 b17) b113 b124 b119 b114 (neg2 b74) b231 (neg2 b75) (neg2 b14) b71 (neg2 b38) (neg2 b3) (neg2 b27) b105 (neg2 b25) (neg2 b33)
  have b5 : ¬ v 5 := u4x0 h.g0.c74 (neg2 b15) (neg2 b27) (neg2 b32)
  exact u2x2 (d7947 v h) (neg2 b159) b5

theorem d11668 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 6 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b38 : v 38 := u5x2 h.g16.c1950 b35 b73 b39 b40
  have b74 : v 74 := u5x2 h.g16.c1932 b35 b73 b39 b40
  have b82 : ¬ v 82 := u5x2 h.g16.c1941 b35 b73 b39 b40
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b3 : ¬ v 3 := u13x0 (d11667 v h) b124 b119 b114 (neg2 b74) (neg2 b38) b39 b6 b30 b40 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b17 : v 17 := u5x0 (d11505 v h) (neg2 b75) b113 (neg2 b74) (neg2 b76)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : v 72 := u5x4 h.g14.c1617 b26 b69 b30 b71
  exact u3x3 h.g23.c3219 (neg2 b116) (neg2 b72) b3

theorem d11669 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 6 ∨ v 35 ∨ v 30 ∨ v 40 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u5x0 (d11655 v h) b40 b73 (neg2 b25) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b26 : v 26 := u5x0 h.g14.c1617 b69 b30 b71 b72
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b38 : v 38 := u5x2 h.g15.c1863 b34 b69 b71 b40
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  exact u4x4 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33) (neg2 b38)

theorem d11670 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 75 ∨ ¬ v 38 ∨ v 14 ∨ ¬ v 39 ∨ ¬ v 76 ∨ v 105 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b11 : v 11 := u7x0 (d11504 v h) b210 b174 b246 b175 b211 b247
  have b13 : ¬ v 13 := u4x1 h.g1.c110 (neg2 b11) (neg2 b38) (neg2 b39)
  have b74 : ¬ v 74 := u6x0 (d11585 v h) b13 b215 b179 b251 b23
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

end Cached8101.EightSquare
