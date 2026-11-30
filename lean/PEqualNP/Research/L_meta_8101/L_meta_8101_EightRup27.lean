import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup26

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d16006 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 43 ∨ v 267 ∨ v 154 ∨ ¬ v 22 ∨ v 77 ∨ v 261 ∨ ¬ v 5 ∨ v 155 ∨ v 18 ∨ v 124 ∨ v 79 ∨ v 80 ∨ v 123 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b125 : v 125 := u10x1 (d15749 v h) b261 b155 b124 b267 b43 b156 b154 b123 b6
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b19 : v 19 := u3x2 h.g23.c3278 (neg2 b125) (neg2 b75)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b36 : v 36 := u5x0 h.g17.c2026 b77 b38 (neg2 b83) b80
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d16007 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 71 ∨ v 43 ∨ ¬ v 22 ∨ v 41 ∨ v 77 ∨ ¬ v 127 ∨ v 155 ∨ v 18 ∨ v 101 ∨ v 79 ∨ v 80 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b72 : ¬ v 72 := u3x1 h.g24.c3285 (neg2 b126) b6
  have b19 : v 19 := u3x2 h.g24.c3286 (neg2 b126) (neg2 b76)
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b60 : v 60 := u5x0 h.g21.c2989 b77 (neg2 b94) b79 b80
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  exact u4x4 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58) (neg2 b60)

theorem d16008 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b3 : v 3 := u5x0 (d15971 v h) b18 (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u7x1 (d15970 v h) (neg2 b3) (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b127 : v 127 := u6x0 (d15997 v h) (neg2 b26) b80 (neg2 b25) b33 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b77 : ¬ v 77 := u11x0 (d16004 v h) (neg2 b127) b27 (neg2 b3) (neg2 b26) b69 b79 b80 (neg2 b25) b81 (neg2 b225)
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b41 : ¬ v 41 := u7x0 (d15480 v h) b80 b79 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b265 : v 265 := u16x0 (d16005 v h) (neg2 b22) b41 (neg2 b78) (neg2 b158) b333 b305 (neg2 b5) b27 b4 (neg2 b3) b18 b69 (neg2 b25) b118 (neg2 b225)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b71 : ¬ v 71 := u10x0 (d15922 v h) b4 b267 b154 b124 b155 b261 b43 b123 b6
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b107 : ¬ v 107 := u15x0 (d16006 v h) b43 b267 b154 (neg2 b22) b77 b261 (neg2 b5) b155 b18 b124 b79 b80 b123 b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b76 : ¬ v 76 := u14x0 (d16007 v h) b71 b43 (neg2 b22) b41 b77 (neg2 b127) b155 b18 b101 b79 b80 b33 (neg2 b225)
  have b75 : v 75 := u8x0 (d15980 v h) b76 (neg2 b78) b27 (neg2 b3) (neg2 b70) (neg2 b25) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b157 : v 157 := u6x1 (d12310 v h) b18 (neg2 b75) b155 (neg2 b158) (neg2 b73)
  have b125 : v 125 := u10x1 (d15749 v h) b261 b155 b124 b267 b43 b156 b154 b123 b6
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b19 : v 19 := u3x2 h.g23.c3278 (neg2 b125) (neg2 b75)
  have b42 : v 42 := u13x8 (d15884 v h) (neg2 b88) b43 b120 b228 b192 b227 b191 b119 b190 b226 b118 b6
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b2 : v 2 := u4x2 (d7862 v h) b72 b71 b11
  have b235 : v 235 := u7x0 (d15893 v h) (neg2 b7) (neg2 b2) b163 b199 b20 b18
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b204 : v 204 := u5x3 h.g37.c4818 b27 (neg2 b127) b43 (neg2 b235)
  exact u5x5 (d10432 v h) b44 (neg2 b127) b43 (neg2 b204) (neg2 b235)

theorem d16009 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ v 72 ∨ ¬ v 88 ∨ ¬ v 107 ∨ v 71 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 5 ∨ v 69 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b59 : ¬ v 59 := u7x0 (d10877 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  exact u6x6 (d15332 v h) (neg2 b88) b33 b115 b223 b41 (neg2 b225)

theorem d16010 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 224 ∨ v 116 ∨ v 72 ∨ v 156 ∨ v 71 ∨ ¬ v 43 ∨ v 122 ∨ v 314 ∨ v 12 ∨ ¬ v 78 ∨ ¬ v 158 ∨ v 313 ∨ ¬ v 5 ∨ ¬ v 26 ∨ v 101 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b3 : v 3 := u5x0 (d15971 v h) b18 (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b29 : ¬ v 29 := u9x1 (d15276 v h) b116 b68 b224 b101 b33 (neg2 b26) (neg2 b25) (neg2 b225)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b248 : ¬ v 248 := u5x4 h.g41.c5523 b12 b122 b46 b194
  have b315 : ¬ v 315 := u3x0 h.g49.c6881 (neg2 b208) b29
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  exact u5x5 h.g49.c6892 (neg2 b78) b313 b314 b315 b316

theorem d16011 (v : Nat → Prop) (h : Inputs v) : v 105 ∨ ¬ v 43 ∨ ¬ v 22 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 127 ∨ ¬ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : ¬ v 105 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b3 : v 3 := u5x0 (d15971 v h) b18 (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u7x1 (d15970 v h) (neg2 b3) (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b265 : v 265 := u16x0 (d16005 v h) (neg2 b22) b41 (neg2 b78) (neg2 b158) b333 b305 (neg2 b5) b27 b4 (neg2 b3) b18 b69 (neg2 b25) b118 (neg2 b225)
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b2 : v 2 := u19x0 (d16010 v h) b224 b116 b72 b156 b71 (neg2 b43) b122 b314 b12 (neg2 b78) (neg2 b158) b313 (neg2 b5) (neg2 b26) b101 (neg2 b25) b33 (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b34 : ¬ v 34 := u12x1 (d16009 v h) (neg2 b2) b72 (neg2 b88) (neg2 b107) b71 (neg2 b43) b41 (neg2 b5) b69 b33 (neg2 b225)
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  exact u5x5 h.g24.c3291 (neg2 b127) b123 b124 b125 b126

theorem d16012 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 83 ∨ v 234 ∨ v 198 ∨ ¬ v 349 ∨ ¬ v 87 ∨ v 229 ∨ v 226 ∨ v 231 ∨ v 195 ∨ ¬ v 43 ∨ v 122 ∨ v 12 ∨ v 20 ∨ v 163 ∨ ¬ v 5 ∨ v 227 ∨ v 18 ∨ v 196 ∨ v 79 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : v 349 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b194 : ¬ v 194 := u3x1 h.g52.c7160 (neg2 b349) b42
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b7 : ¬ v 7 := u7x1 (d15893 v h) b235 (neg2 b2) b163 b199 b20 b18
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d16013 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 75 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b3 : v 3 := u5x0 (d15971 v h) b18 (neg2 b25) b33 (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b27 : ¬ v 27 := u7x1 (d15970 v h) (neg2 b3) (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b127 : v 127 := u6x0 (d15997 v h) (neg2 b26) b80 (neg2 b25) b33 (neg2 b225)
  have b77 : ¬ v 77 := u11x0 (d16004 v h) (neg2 b127) b27 (neg2 b3) (neg2 b26) b69 b79 b80 (neg2 b25) b81 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b41 : ¬ v 41 := u7x0 (d15480 v h) b80 b79 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b76 : v 76 := u8x1 (d15980 v h) b75 (neg2 b78) b27 (neg2 b3) (neg2 b70) (neg2 b25) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b43 : v 43 := u6x0 (d16008 v h) (neg2 b26) b80 (neg2 b25) b33 (neg2 b225)
  have b105 : v 105 := u11x0 (d16011 v h) (neg2 b43) (neg2 b22) b41 (neg2 b78) (neg2 b127) (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b265 : v 265 := u16x0 (d16005 v h) (neg2 b22) b41 (neg2 b78) (neg2 b158) b333 b305 (neg2 b5) b27 b4 (neg2 b3) b18 b69 (neg2 b25) b118 (neg2 b225)
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b2 : ¬ v 2 := u22x0 (d16012 v h) (neg2 b34) (neg2 b83) b234 b198 (neg2 b349) (neg2 b87) b229 b226 b231 b195 (neg2 b43) b122 b12 b20 b163 (neg2 b5) b227 b18 b196 b79 b80
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b37 : v 37 := u6x4 (d14620 v h) b67 b115 (neg2 b225) b33 b223
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b315 : ¬ v 315 := u3x0 h.g49.c6881 (neg2 b208) b29
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b32 : v 32 := u5x4 h.g15.c1736 b27 b29 b74 b75
  have b316 : v 316 := u5x4 h.g49.c6892 (neg2 b78) b313 b314 b315
  have b35 : ¬ v 35 := u4x0 h.g7.c631 (neg2 b37) (neg2 b43) (neg2 b45)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  have b235 : ¬ v 235 := u3x1 h.g49.c6887 (neg2 b316) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  exact u9x9 (d11706 v h) b163 b24 (neg2 b32) b235 b197 b196 b198 b40 (neg2 b25)

theorem d16014 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 43 ∨ ¬ v 22 ∨ v 77 ∨ ¬ v 5 ∨ v 79 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : ¬ v 46 := u4x3 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d16015 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b3 : v 3 := u5x0 (d15971 v h) b18 (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u7x1 (d15970 v h) (neg2 b3) (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b127 : v 127 := u6x0 (d15997 v h) (neg2 b26) b80 (neg2 b25) b33 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b77 : ¬ v 77 := u11x0 (d16004 v h) (neg2 b127) b27 (neg2 b3) (neg2 b26) b69 b79 b80 (neg2 b25) b81 (neg2 b225)
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b41 : ¬ v 41 := u7x0 (d15480 v h) b80 b79 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b43 : v 43 := u6x0 (d16008 v h) (neg2 b26) b80 (neg2 b25) b33 (neg2 b225)
  have b105 : v 105 := u11x0 (d16011 v h) (neg2 b43) (neg2 b22) b41 (neg2 b78) (neg2 b127) (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b19 : ¬ v 19 := u7x0 (d16014 v h) (neg2 b43) (neg2 b22) b77 (neg2 b5) b79 b80
  have b75 : v 75 := u7x1 (d16013 v h) b19 (neg2 b26) b80 (neg2 b25) b33 (neg2 b225)
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b157 : v 157 := u6x1 (d12310 v h) b18 (neg2 b75) b155 (neg2 b158) (neg2 b73)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b234 : ¬ v 234 := u10x0 (d15863 v h) (neg2 b43) b4 (neg2 b158) (neg2 b126) b72 (neg2 b5) b69 b154 b189
  have b198 : ¬ v 198 := u3x2 (d12328 v h) (neg2 b126) (neg2 b157)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b29 : ¬ v 29 := u8x0 (d15861 v h) (neg2 b34) b235 b199 (neg2 b26) b163 (neg2 b25) (neg2 b17)
  have b10 : ¬ v 10 := u8x0 (d9982 v h) (neg2 b36) b163 (neg2 b3) (neg2 b8) (neg2 b17) b235 b199
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b14 : v 14 := u5x3 h.g11.c1180 b6 b10 (neg2 b70) b76
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d16016 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 18 ∨ v 19 ∨ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  exact u13x13 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123

theorem d16017 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 43 ∨ v 18 ∨ v 19 ∨ ¬ v 3 ∨ v 265 ∨ v 26 ∨ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b8 : v 8 := u8x1 (d15247 v h) b80 b78 (neg2 b70) b20 b79 (neg2 b3) (neg2 b17)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d16018 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 10 ∨ ¬ v 20 ∨ ¬ v 3 ∨ v 78 ∨ v 79 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  exact u5x5 h.g18.c2384 b44 b45 b78 b79 b80

theorem d16019 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 22 ∨ v 4 ∨ v 41 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 127 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b23 : v 23 := u5x3 h.g12.c1379 b18 b69 b22 b72
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b30 : ¬ v 30 := u14x1 (d15799 v h) b127 b72 b69 b156 b120 b26 (neg2 b27) b41 (neg2 b3) b80 (neg2 b25) b33 (neg2 b225)
  exact u5x5 h.g14.c1623 b26 b69 b30 b31 b72

theorem d16020 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 119 ∨ v 4 ∨ v 159 ∨ ¬ v 168 ∨ ¬ v 163 ∨ v 165 ∨ v 8 ∨ v 164 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 160 ∨ v 118 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b167 : ¬ v 167 := u3x0 h.g26.c3550 (neg2 b72) b8
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b166 : v 166 := u5x3 h.g26.c3556 (neg2 b168) b164 b165 b167
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b36 : v 36 := u3x2 h.g26.c3545 (neg2 b166) (neg2 b83)
  exact u4x4 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35) (neg2 b36)

theorem d16021 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 159 ∨ v 43 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 127 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b20 : v 20 := u12x0 (d16017 v h) b43 b18 b19 (neg2 b3) b265 b26 b69 b79 b80 (neg2 b25) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b41 : ¬ v 41 := u8x0 (d16018 v h) (neg2 b10) (neg2 b20) (neg2 b3) b78 b79 b80 (neg2 b17)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b5 : v 5 := u8x0 (d16016 v h) b18 b19 b26 b69 (neg2 b25) b123 (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b164 : ¬ v 164 := u3x0 h.g26.c3528 (neg2 b77) b28
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b72 : ¬ v 72 := u14x0 (d16020 v h) b119 b4 b159 (neg2 b168) (neg2 b163) b165 b8 b164 (neg2 b5) (neg2 b7) b160 b118 b6
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b22 : v 22 := u12x1 (d16019 v h) b72 b4 b41 b18 (neg2 b27) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b166 : ¬ v 166 := u3x0 h.g26.c3542 (neg2 b71) b8
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b167 : v 167 := u5x4 h.g26.c3556 (neg2 b168) b164 b165 b166
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3818 (neg2 b77) b30
  have b245 : ¬ v 245 := u3x0 h.g32.c4050 (neg2 b77) b30
  have b176 : ¬ v 176 := u3x1 h.g45.c6509 (neg2 b270) b30
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b38 : v 38 := u8x7 (d11296 v h) (neg2 b84) b176 b140 b210 b246 b245 b209
  have b36 : v 36 := u3x2 h.g26.c3553 (neg2 b167) (neg2 b84)
  exact u4x4 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d16023 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 4 ∨ v 159 ∨ v 231 ∨ ¬ v 208 ∨ v 199 ∨ v 350 ∨ v 348 ∨ ¬ v 10 ∨ v 43 ∨ v 18 ∨ v 127 ∨ v 160 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b45 : v 45 := u3x2 h.g52.c7163 (neg2 b349) (neg2 b208)
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d16024 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 43 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 127 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b20 : v 20 := u12x0 (d16017 v h) b43 b18 b19 (neg2 b3) b265 b26 b69 b79 b80 (neg2 b25) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b41 : ¬ v 41 := u8x0 (d16018 v h) (neg2 b10) (neg2 b20) (neg2 b3) b78 b79 b80 (neg2 b17)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b4 : v 4 := u11x0 (d16021 v h) b159 b43 b18 (neg2 b27) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b72 : ¬ v 72 := u14x0 (d16023 v h) (neg2 b4) b159 b231 (neg2 b208) b199 b350 b348 (neg2 b10) b43 b18 b127 b160 b6
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b235 : v 235 := u5x4 h.g35.c4465 b18 b127 b42 b199
  exact u4x4 (d12728 v h) (neg2 b235) b231 b233 b234

theorem d16025 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 127 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b20 : v 20 := u12x0 (d16017 v h) b43 b18 b19 (neg2 b3) b265 b26 b69 b79 b80 (neg2 b25) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b41 : ¬ v 41 := u8x0 (d16018 v h) (neg2 b10) (neg2 b20) (neg2 b3) b78 b79 b80 (neg2 b17)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b339 : ¬ v 339 := u3x0 h.g51.c7080 (neg2 b208) b21
  have b75 : v 75 := u10x0 (d16024 v h) b43 b18 (neg2 b27) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b235 : ¬ v 235 := u3x1 h.g51.c7086 (neg2 b340) b19
  have b4 : v 4 := u11x0 (d16021 v h) b159 b43 b18 (neg2 b27) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d16026 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 159 ∨ v 18 ∨ v 19 ∨ ¬ v 3 ∨ v 265 ∨ v 26 ∨ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b8 : v 8 := u8x1 (d15247 v h) b80 b78 (neg2 b70) b20 b79 (neg2 b3) (neg2 b17)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : v 195 := u7x4 (d11410 v h) b6 (neg2 b70) b198 b19 (neg2 b199) b105
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b52 : v 52 := u5x0 h.g20.c2682 (neg2 b89) b78 b79 b80
  exact u4x4 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49) (neg2 b52)

theorem d16027 (v : Nat → Prop) (h : Inputs v) : v 105 ∨ v 155 ∨ v 159 ∨ v 378 ∨ v 376 ∨ ¬ v 5 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 265 ∨ v 154 ∨ v 26 ∨ v 69 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : ¬ v 105 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b24 : v 24 := u3x2 h.g45.c6486 (neg2 b267) (neg2 b220)
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1619 b26 b69 b71 b32
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  exact u7x7 (d11173 v h) b22 b18 b11 b176 b69 (neg2 b75) b12

theorem d16028 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 4 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 127 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b43 : v 43 := u9x0 (d16025 v h) b18 (neg2 b27) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b20 : v 20 := u12x0 (d16026 v h) b159 b18 b19 (neg2 b3) b265 b26 b69 b79 b80 (neg2 b25) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b155 : ¬ v 155 := u6x0 (d15809 v h) (neg2 b10) b101 b41 b33 (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b5 : v 5 := u8x0 (d16016 v h) b18 b19 b26 b69 (neg2 b25) b123 (neg2 b225)
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b22 : v 22 := u12x1 (d16019 v h) b72 b4 b41 b18 (neg2 b27) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b31 : v 31 := u5x3 h.g14.c1677 b26 b29 b30 b72
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  have b42 : v 42 := u14x0 (d15928 v h) (neg2 b377) (neg2 b88) b228 b120 b226 (neg2 b20) b227 b119 b265 b18 (neg2 b3) b118 (neg2 b17)
  have b2 : v 2 := u4x3 (d7868 v h) b72 b13 b11
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d16029 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 71 ∨ v 229 ∨ v 121 ∨ v 227 ∨ v 119 ∨ v 8 ∨ v 44 ∨ ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 226 ∨ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b42 : ¬ v 42 := u7x2 (d15798 v h) (neg2 b5) (neg2 b43) b12 (neg2 b30) (neg2 b27) (neg2 b225)
  have b87 : v 87 := u7x2 (d13268 v h) b42 b46 b85 b71 b69 b101
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b194 : ¬ v 194 := u3x1 h.g52.c7160 (neg2 b349) b42
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g38.c4953 b8 b122 b44 b194 b230

theorem d16030 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 229 ∨ v 121 ∨ v 157 ∨ v 162 ∨ v 4 ∨ v 155 ∨ v 21 ∨ ¬ v 20 ∨ v 9 ∨ ¬ v 43 ∨ ¬ v 5 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 265 ∨ v 226 ∨ v 154 ∨ ¬ v 7 ∨ v 26 ∨ v 69 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b30 : ¬ v 30 := u17x0 (d16029 v h) b71 b229 b121 b227 b119 b8 b44 (neg2 b43) (neg2 b5) (neg2 b27) (neg2 b3) b226 b69 (neg2 b25) b118 (neg2 b225)
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b22 : v 22 := u5x2 h.g13.c1429 b18 b21 b71 b24
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b122 : v 122 := u15x0 (d15995 v h) b226 b229 b157 (neg2 b43) (neg2 b22) b154 b350 b348 b265 b4 (neg2 b3) b18 (neg2 b70) (neg2 b225)
  have b2 : v 2 := u5x0 h.g9.c860 b9 b11 b71 b15
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 (d12724 v h) (neg2 b267) (neg2 b261)

theorem d16031 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 127 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : v 43 := u9x0 (d16025 v h) b18 (neg2 b27) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b20 : v 20 := u12x0 (d16026 v h) b159 b18 b19 (neg2 b3) b265 b26 b69 b79 b80 (neg2 b25) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b155 : ¬ v 155 := u6x0 (d15809 v h) (neg2 b10) b101 b41 b33 (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b5 : v 5 := u8x0 (d16016 v h) b18 b19 b26 b69 (neg2 b25) b123 (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b164 : ¬ v 164 := u3x0 h.g26.c3528 (neg2 b77) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b72 : v 72 := u10x0 (d16028 v h) b4 b18 (neg2 b27) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b71 : v 71 := u24x0 (d16030 v h) b229 b121 b157 b162 b4 b155 b21 (neg2 b20) b9 (neg2 b43) (neg2 b5) b18 (neg2 b27) (neg2 b3) b265 b226 b154 (neg2 b7) b26 b69 (neg2 b25) b118 (neg2 b225)
  have b166 : ¬ v 166 := u3x0 h.g26.c3542 (neg2 b71) b8
  have b130 : ¬ v 130 := u3x0 h.g24.c3310 (neg2 b71) b8
  have b238 : ¬ v 238 := u3x0 h.g31.c4006 (neg2 b71) b8
  exact u10x10 (d15120 v h) (neg2 b72) b166 b130 b238 b236 b164 b128 b204 b8 (neg2 b70)

theorem d16032 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 72 ∨ v 42 ∨ ¬ v 73 ∨ ¬ v 43 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 26 ∨ v 69 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b23 : v 23 := u5x3 h.g12.c1379 b18 b69 b22 b72
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1623 b26 b69 b31 b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b87 : ¬ v 87 := u5x3 h.g17.c2189 b42 b69 b46 b72
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b139 : ¬ v 139 := u3x0 h.g24.c3371 (neg2 b88) b46
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  exact u8x8 (d14522 v h) (neg2 b73) b176 b12 b247 b139 b211 b22 (neg2 b71)

theorem d16033 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 238 ∨ v 161 ∨ v 42 ∨ v 237 ∨ v 159 ∨ v 204 ∨ v 44 ∨ v 236 ∨ v 26 ∨ v 160 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b240 : v 240 := u5x4 h.g36.c4573 b26 (neg2 b122) b42 b204
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  exact u5x5 h.g32.c4020 (neg2 b240) b236 b237 b238 b239

theorem d16034 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 42 ∨ ¬ v 73 ∨ v 8 ∨ v 281 ∨ v 29 ∨ v 44 ∨ ¬ v 43 ∨ v 236 ∨ ¬ v 5 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 265 ∨ v 26 ∨ v 69 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b238 : ¬ v 238 := u3x0 h.g31.c4006 (neg2 b71) b8
  have b22 : v 22 := u12x0 (d16032 v h) b72 b42 (neg2 b73) (neg2 b43) b18 (neg2 b27) (neg2 b3) b26 b69 (neg2 b25) (neg2 b225)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b31 : v 31 := u5x3 h.g14.c1677 b26 b29 b30 b72
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b163 : ¬ v 163 := u12x0 (d16033 v h) b238 b161 b42 b237 b159 b204 b44 b236 b26 b160 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  exact u3x3 h.g47.c6625 (neg2 b284) (neg2 b252) b23

theorem d16035 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 71 ∨ ¬ v 72 ∨ v 42 ∨ ¬ v 73 ∨ ¬ v 43 ∨ ¬ v 5 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 26 ∨ v 69 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b24 : v 24 := u5x4 h.g12.c1375 b18 b69 b22 b71
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1619 b26 b69 b71 b32
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b87 : v 87 := u7x2 (d13268 v h) b42 b46 b85 b71 b69 b101
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b246 : ¬ v 246 := u3x0 h.g32.c4060 (neg2 b87) b46
  have b212 : ¬ v 212 := u3x1 h.g52.c7164 (neg2 b349) b46
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d16036 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 239 ∨ v 162 ∨ v 42 ∨ v 237 ∨ v 159 ∨ v 204 ∨ v 44 ∨ v 236 ∨ v 26 ∨ v 160 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b240 : v 240 := u5x4 h.g36.c4573 b26 (neg2 b122) b42 b204
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  exact u5x5 h.g32.c4020 (neg2 b240) b236 b237 b238 b239

theorem d16037 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 127 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b5 : v 5 := u8x0 (d16016 v h) b18 b19 b26 b69 (neg2 b25) b123 (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b43 : v 43 := u9x0 (d16025 v h) b18 (neg2 b27) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b20 : v 20 := u12x0 (d16026 v h) b159 b18 b19 (neg2 b3) b265 b26 b69 b79 b80 (neg2 b25) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b155 : ¬ v 155 := u6x0 (d15809 v h) (neg2 b10) b101 b41 b33 (neg2 b225)
  have b105 : v 105 := u15x0 (d16027 v h) b155 b159 b378 b376 (neg2 b5) b18 (neg2 b27) (neg2 b3) b265 b154 b26 b69 (neg2 b25) (neg2 b225)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b4 : v 4 := u9x0 (d16031 v h) b18 (neg2 b27) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b72 : v 72 := u18x0 (d16034 v h) b42 (neg2 b73) b8 b281 b29 b44 (neg2 b43) b236 (neg2 b5) b18 (neg2 b27) (neg2 b3) b265 b26 b69 (neg2 b25) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b163 : ¬ v 163 := u12x0 (d16036 v h) b239 b162 b42 b237 b159 b204 b44 b236 b26 b160 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b230 : ¬ v 230 := u6x2 (d13258 v h) b18 b281 b283 (neg2 b73) (neg2 b158)
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b132 : ¬ v 132 := u5x1 h.g38.c4980 b8 b44 b194 b230
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b244 : ¬ v 244 := u5x4 h.g41.c5342 b29 b132 b168 b204
  exact u2x2 h.g47.c6619 (neg2 b284) b244

theorem d16038 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 43 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 265 ∨ v 78 ∨ ¬ v 70 ∨ v 79 ∨ v 80 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b20 : v 20 := u8x4 (d15247 v h) b80 b8 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b41 : ¬ v 41 := u8x0 (d16018 v h) (neg2 b10) (neg2 b20) (neg2 b3) b78 b79 b80 (neg2 b17)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d16039 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 27 ∨ ¬ v 3 ∨ v 127 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : v 18 := u8x0 (d16037 v h) (neg2 b27) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b8 : v 8 := u10x0 (d16038 v h) b43 (neg2 b18) (neg2 b3) b265 b78 (neg2 b70) b79 b80 (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b5 : v 5 := u8x6 (d15566 v h) (neg2 b162) b41 (neg2 b21) (neg2 b18) b101 b33 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b120 : v 120 := u14x5 (d15799 v h) b127 (neg2 b30) b72 b69 b156 b26 (neg2 b27) b41 (neg2 b3) b80 (neg2 b25) b33 (neg2 b225)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b35 : ¬ v 35 := u8x5 (d12341 v h) (neg2 b30) b72 b71 (neg2 b83) (neg2 b27) (neg2 b5) b69
  exact u3x3 h.g22.c3147 (neg2 b107) (neg2 b83) b35

theorem d16040 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 265 ∨ v 78 ∨ ¬ v 70 ∨ v 79 ∨ v 80 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b20 : v 20 := u8x4 (d15247 v h) b80 b8 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u3x0 h.g45.c6483 (neg2 b208) b21
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d16041 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 42 ∨ v 71 ∨ ¬ v 43 ∨ ¬ v 27 ∨ ¬ v 77 ∨ v 26 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  exact u4x4 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43) (neg2 b46)

theorem d16042 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 3 ∨ v 127 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b18 : v 18 := u8x0 (d16037 v h) (neg2 b27) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b43 : v 43 := u8x0 (d16039 v h) (neg2 b27) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b8 : v 8 := u9x0 (d16040 v h) (neg2 b18) (neg2 b3) b265 b78 (neg2 b70) b79 b80 (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b261 : ¬ v 261 := u15x0 (d15957 v h) b41 (neg2 b43) b265 b161 (neg2 b7) b101 (neg2 b21) b160 b20 b26 (neg2 b18) b159 b33 (neg2 b225)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b5 : v 5 := u4x2 (d15559 v h) (neg2 b267) b10 (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b42 : ¬ v 42 := u4x2 h.g5.c430 (neg2 b18) (neg2 b21) (neg2 b45)
  have b72 : v 72 := u8x0 (d16041 v h) b42 b71 (neg2 b43) (neg2 b27) (neg2 b77) b26 b69
  have b14 : v 14 := u5x3 h.g11.c1181 b6 b10 (neg2 b70) (neg2 b72)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b349 : ¬ v 349 := u2x0 h.g52.c7158 b216
  exact u4x4 h.g53.c7174 (neg2 b87) b348 b349 b350

theorem d16043 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 3 ∨ v 78 ∨ ¬ v 70 ∨ v 79 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u7x4 (d15557 v h) (neg2 b41) b79 b78 b80 (neg2 b3) (neg2 b17)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b20 : v 20 := u8x4 (d15247 v h) b80 b8 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  exact u8x8 (d16018 v h) (neg2 b41) (neg2 b10) (neg2 b20) (neg2 b3) b78 b79 b80 (neg2 b17)

theorem d16044 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 162 ∨ v 41 ∨ ¬ v 107 ∨ v 159 ∨ v 265 ∨ v 160 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d16045 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 43 ∨ ¬ v 19 ∨ ¬ v 72 ∨ v 74 ∨ v 27 ∨ ¬ v 3 ∨ v 78 ∨ ¬ v 70 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b41 : ¬ v 41 := u7x0 (d16043 v h) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b17)
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b8 : v 8 := u11x0 (d15972 v h) (neg2 b77) b20 b27 (neg2 b3) b74 (neg2 b70) b79 b80 (neg2 b25) (neg2 b225)
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  have b44 : v 44 := u5x0 h.g18.c2384 b45 b78 b79 b80
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b5 : ¬ v 5 := u4x0 h.g1.c126 (neg2 b7) (neg2 b43) (neg2 b44)
  have b47 : ¬ v 47 := u4x3 h.g3.c301 (neg2 b8) (neg2 b14) (neg2 b44)
  have b68 : ¬ v 68 := u5x4 h.g9.c874 b5 b73 b74 b13
  have b66 : ¬ v 66 := u4x1 (d8473 v h) b13 b23 b5
  exact u5x5 h.g17.c2147 b41 b45 b66 b47 b68

theorem d16046 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 27 ∨ ¬ v 3 ∨ v 265 ∨ v 26 ∨ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b41 : ¬ v 41 := u7x0 (d16043 v h) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b17)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b19 : v 19 := u13x11 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b123
  have b43 : v 43 := u8x0 (d16044 v h) b162 b41 (neg2 b107) b159 b265 b160 (neg2 b225)
  have b20 : v 20 := u13x0 (d16045 v h) (neg2 b43) (neg2 b19) (neg2 b72) b74 b27 (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b25) (neg2 b225)
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b44 : ¬ v 44 := u4x3 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b43)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b37 : v 37 := u5x1 h.g17.c2059 b36 b78 b79 b80
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  exact u4x4 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43) (neg2 b45)

theorem d16047 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 27 ∨ ¬ v 3 ∨ v 265 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b18 : v 18 := u11x0 (d16046 v h) b27 (neg2 b3) b265 b26 b69 b79 b80 (neg2 b25) b123 (neg2 b225)
  have b8 : v 8 := u9x0 (d16040 v h) (neg2 b18) (neg2 b3) b265 b78 (neg2 b70) b79 b80 (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b41 : ¬ v 41 := u7x0 (d16043 v h) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b17)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b76 : ¬ v 76 := u11x1 (d15967 v h) b43 b265 (neg2 b107) (neg2 b21) b41 b101 (neg2 b18) b159 b33 (neg2 b225)
  have b162 : v 162 := u8x1 (d16044 v h) b43 b41 (neg2 b107) b159 b265 b160 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b74 : v 74 := u5x2 h.g15.c1713 b27 (neg2 b77) b31 b76
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b68 : ¬ v 68 := u4x0 (d13174 v h) b23 b13 (neg2 b74)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b115 : v 115 := u9x0 (d15372 v h) (neg2 b21) b68 (neg2 b18) (neg2 b88) b101 b33 b41 (neg2 b225)
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b271 : v 271 := u5x4 (d10668 v h) b267 b20 b265 b269
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b216 : ¬ v 216 := u3x1 h.g46.c6518 (neg2 b271) b31
  exact u2x2 h.g52.c7133 (neg2 b346) b216

theorem d16048 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 29 ∨ v 10 ∨ v 20 ∨ v 265 ∨ v 26 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b271 : v 271 := u5x4 (d10668 v h) b267 b20 b265 b269
  exact u3x3 h.g45.c6516 (neg2 b271) (neg2 b208) b29

theorem d16049 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 199 ∨ v 224 ∨ v 42 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 107 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 77 ∨ v 26 ∨ v 69 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b2 : v 2 := u7x1 (d15736 v h) b71 (neg2 b5) b42 (neg2 b43) b72 b69
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b59 : ¬ v 59 := u7x0 (d10877 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  exact u4x4 h.g50.c6992 (neg2 b94) b326 b327 b328

theorem d16050 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 127 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b27 : ¬ v 27 := u7x0 (d16042 v h) (neg2 b3) b127 b80 (neg2 b25) b33 (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b41 : ¬ v 41 := u7x0 (d16043 v h) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b17)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b18 : v 18 := u11x0 (d16046 v h) b27 (neg2 b3) b265 b26 b69 b79 b80 (neg2 b25) b123 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b8 : v 8 := u9x0 (d16040 v h) (neg2 b18) (neg2 b3) b265 b78 (neg2 b70) b79 b80 (neg2 b225)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b43 : v 43 := u8x0 (d16047 v h) b27 (neg2 b3) b265 b80 (neg2 b25) b33 (neg2 b225)
  have b5 : v 5 := u7x0 (d16048 v h) b29 b10 b20 b265 b26 (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b19 : ¬ v 19 := u4x0 h.g5.c435 (neg2 b21) (neg2 b43) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g5.c430 (neg2 b18) (neg2 b21) (neg2 b45)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b261 : ¬ v 261 := u15x0 (d15957 v h) b41 (neg2 b43) b265 b161 (neg2 b7) b101 (neg2 b21) b160 b20 b26 (neg2 b18) b159 b33 (neg2 b225)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b224 : ¬ v 224 := u11x0 (d15227 v h) b33 b23 b155 b124 b160 b125 b161 b123 b350 b41
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b198 : v 198 := u7x2 (d11410 v h) b6 (neg2 b70) b19 b195 (neg2 b199) b105
  have b72 : v 72 := u14x0 (d16049 v h) (neg2 b199) b224 b42 (neg2 b5) (neg2 b43) (neg2 b107) b71 (neg2 b3) (neg2 b77) b26 b69 (neg2 b25) (neg2 b225)
  exact u3x3 h.g29.c3749 (neg2 b198) (neg2 b72) b6

theorem d16051 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 79 ∨ ¬ v 225 ∨ v 33 ∨ ¬ v 25 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u7x0 (d15627 v h) b33 b79 b80 (neg2 b25) b3 (neg2 b225)
  exact u5x5 (d15971 v h) b3 b18 (neg2 b25) b33 (neg2 b225)

theorem d16052 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 267 ∨ v 270 ∨ v 261 ∨ ¬ v 3 ∨ v 78 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b208 : ¬ v 208 := u3x1 h.g45.c6516 (neg2 b271) b29
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d16053 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 155 ∨ v 21 ∨ ¬ v 10 ∨ v 199 ∨ v 43 ∨ v 19 ∨ v 74 ∨ v 18 ∨ v 159 ∨ v 350 ∨ v 348 ∨ ¬ v 127 ∨ v 154 ∨ ¬ v 70 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b4 : v 4 := u10x1 (d15922 v h) (neg2 b71) b267 b154 b124 b155 b261 b43 b123 b6
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b156 : v 156 := u10x6 (d15749 v h) b261 b125 b155 b124 b267 b43 b154 b123 b6
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b194 : ¬ v 194 := u3x1 h.g52.c7160 (neg2 b349) b42
  have b230 : v 230 := u5x4 h.g37.c4736 b6 (neg2 b127) b43 b194
  have b235 : ¬ v 235 := u5x4 h.g37.c4737 b6 (neg2 b127) b43 b194
  have b34 : v 34 := u5x1 h.g35.c4520 b18 b42 b199 (neg2 b230)
  have b37 : v 37 := u5x1 h.g40.c5314 b21 b163 b199 b235
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d16054 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 19 ∨ v 18 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b3 : v 3 := u6x0 (d16051 v h) b79 (neg2 b225) b33 (neg2 b25) b80
  have b127 : v 127 := u6x1 (d16050 v h) (neg2 b3) b80 (neg2 b25) b33 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b41 : ¬ v 41 := u7x0 (d16043 v h) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b20 : v 20 := u10x0 (d16052 v h) b267 b270 b261 (neg2 b3) b78 b79 b80 (neg2 b25) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b155 : ¬ v 155 := u6x0 (d15809 v h) (neg2 b10) b101 b41 b33 (neg2 b225)
  have b71 : ¬ v 71 := u17x0 (d16053 v h) b155 b21 (neg2 b10) b199 b43 b19 b74 b18 b159 b350 b348 (neg2 b127) b154 (neg2 b70) b123 (neg2 b225)
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b75 : ¬ v 75 := u3x1 h.g23.c3278 (neg2 b125) b19
  have b87 : ¬ v 87 := u3x1 h.g24.c3280 (neg2 b125) b43
  have b156 : v 156 := u11x7 (d15810 v h) b43 b155 b75 (neg2 b125) (neg2 b127) (neg2 b72) b101 b41 (neg2 b3) (neg2 b225)
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d16055 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 19 ∨ v 18 ∨ v 261 ∨ ¬ v 3 ∨ v 26 ∨ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b41 : ¬ v 41 := u7x0 (d16043 v h) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b265 : v 265 := u12x5 (d16026 v h) b20 b159 b18 b19 (neg2 b3) b26 b69 b79 b80 (neg2 b25) (neg2 b225)
  have b267 : v 267 := u10x1 (d16052 v h) b20 b270 b261 (neg2 b3) b78 b79 b80 (neg2 b25) (neg2 b225)
  exact u2x2 h.g56.c7512 (neg2 b265) (neg2 b267)

theorem d16056 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 155 ∨ v 21 ∨ v 168 ∨ v 8 ∨ v 285 ∨ v 204 ∨ v 44 ∨ v 281 ∨ v 28 ∨ ¬ v 27 ∨ v 18 ∨ v 266 ∨ ¬ v 158 ∨ v 159 ∨ ¬ v 5 ∨ v 378 ∨ v 376 ∨ ¬ v 3 ∨ ¬ v 77 ∨ v 26 ∨ v 69 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b105 : v 105 := u15x0 (d16027 v h) b155 b159 b378 b376 (neg2 b5) b18 (neg2 b27) (neg2 b3) b265 b154 b26 b69 (neg2 b25) (neg2 b225)
  have b194 : ¬ v 194 := u4x1 (d15659 v h) b18 (neg2 b158) b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b287 : ¬ v 287 := u2x0 h.g47.c6644 b208
  have b230 : ¬ v 230 := u6x2 (d13258 v h) b18 b281 b283 (neg2 b73) (neg2 b158)
  have b288 : v 288 := u5x4 h.g47.c6660 (neg2 b77) b285 b286 b287
  have b122 : v 122 := u5x1 h.g38.c4953 b8 b44 b194 b230
  have b240 : ¬ v 240 := u3x1 h.g47.c6656 (neg2 b288) b28
  exact u5x5 h.g36.c4555 b26 (neg2 b122) b168 b204 b240

theorem d16057 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 132 ∨ v 122 ∨ v 155 ∨ v 168 ∨ v 129 ∨ ¬ v 10 ∨ v 8 ∨ v 29 ∨ v 204 ∨ ¬ v 45 ∨ v 44 ∨ v 18 ∨ ¬ v 158 ∨ v 350 ∨ v 348 ∨ v 85 ∨ v 26 ∨ v 160 ∨ v 128 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b130 : ¬ v 130 := u3x0 h.g24.c3310 (neg2 b71) b8
  have b131 : v 131 := u5x4 h.g24.c3324 (neg2 b132) b128 b129 b130
  have b88 : ¬ v 88 := u3x1 h.g24.c3321 (neg2 b131) b44
  have b156 : v 156 := u7x1 (d15213 v h) b88 b155 b160 b161 b18 b85
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b4 : v 4 := u3x2 h.g25.c3476 (neg2 b156) (neg2 b71)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b194 : ¬ v 194 := u3x1 h.g52.c7160 (neg2 b349) b42
  have b230 : v 230 := u5x4 h.g38.c4953 b8 b122 b44 b194
  have b240 : ¬ v 240 := u5x4 h.g38.c4954 b8 b122 b44 b194
  have b34 : v 34 := u5x1 h.g36.c4592 b26 (neg2 b158) b204 (neg2 b230)
  have b37 : v 37 := u5x1 h.g41.c5395 b29 b168 b204 b240
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d16058 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 18 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b3 : v 3 := u6x0 (d16051 v h) b79 (neg2 b225) b33 (neg2 b25) b80
  have b127 : v 127 := u6x1 (d16050 v h) (neg2 b3) b80 (neg2 b25) b33 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b41 : ¬ v 41 := u7x0 (d16043 v h) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b43 : v 43 := u7x0 (d16054 v h) b19 b18 b80 (neg2 b25) b33 (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b20 : v 20 := u11x0 (d16055 v h) b19 b18 b261 (neg2 b3) b26 b69 b79 b80 (neg2 b25) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b155 : ¬ v 155 := u6x0 (d15809 v h) (neg2 b10) b101 b41 b33 (neg2 b225)
  have b265 : v 265 := u24x0 (d16056 v h) b155 b21 b168 b8 b285 b204 b44 b281 b28 (neg2 b27) b18 b266 (neg2 b158) b159 (neg2 b5) b378 b376 (neg2 b3) (neg2 b77) b26 b69 (neg2 b25) (neg2 b225)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b71 : ¬ v 71 := u21x0 (d16057 v h) (neg2 b132) b122 b155 b168 b129 (neg2 b10) b8 b29 b204 (neg2 b45) b44 b18 (neg2 b158) b350 b348 b85 b26 b160 b128 b6
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b130 : v 130 := u5x3 h.g24.c3324 (neg2 b132) b128 b129 b131
  have b87 : ¬ v 87 := u3x1 h.g24.c3313 (neg2 b130) b44
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b230 : v 230 := u5x4 h.g38.c4953 b8 b122 b44 b194
  have b240 : ¬ v 240 := u5x4 h.g38.c4954 b8 b122 b44 b194
  have b34 : v 34 := u5x1 h.g36.c4592 b26 (neg2 b158) b204 (neg2 b230)
  have b37 : v 37 := u5x1 h.g41.c5395 b29 b168 b204 b240
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d16059 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b3 : v 3 := u6x0 (d16051 v h) b79 (neg2 b225) b33 (neg2 b25) b80
  have b127 : v 127 := u6x1 (d16050 v h) (neg2 b3) b80 (neg2 b25) b33 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b41 : ¬ v 41 := u7x0 (d16043 v h) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b27 : ¬ v 27 := u6x0 (d16058 v h) b18 b80 (neg2 b25) b33 (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b265 : v 265 := u11x3 (d16046 v h) b18 b27 (neg2 b3) b26 b69 b79 b80 (neg2 b25) b123 (neg2 b225)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b20 : v 20 := u10x0 (d16052 v h) b267 b270 b261 (neg2 b3) b78 b79 b80 (neg2 b25) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  exact u13x13 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123

theorem d16060 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 27 ∨ ¬ v 18 ∨ ¬ v 127 ∨ ¬ v 3 ∨ v 26 ∨ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b41 : ¬ v 41 := u7x0 (d16043 v h) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b17)
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b267 : v 267 := u10x1 (d16052 v h) b20 b270 b261 (neg2 b3) b78 b79 b80 (neg2 b25) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b42 : ¬ v 42 := u4x2 h.g5.c430 (neg2 b18) (neg2 b21) (neg2 b45)
  have b72 : ¬ v 72 := u3x1 h.g24.c3285 (neg2 b126) b6
  exact u8x8 (d16041 v h) b72 b42 b71 (neg2 b43) (neg2 b27) (neg2 b77) b26 b69

theorem d16061 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 285 ∨ v 2 ∨ ¬ v 27 ∨ v 306 ∨ v 4 ∨ v 286 ∨ v 305 ∨ ¬ v 5 ∨ ¬ v 77 ∨ v 26 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b288 : ¬ v 288 := u3x0 h.g47.c6654 (neg2 b230) b26
  have b11 : v 11 := u6x1 (d10002 v h) (neg2 b230) b305 b4 b273 b2
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b287 : v 287 := u5x3 h.g47.c6660 (neg2 b77) b285 b286 b288
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  exact u3x3 h.g47.c6649 (neg2 b287) (neg2 b212) b30

theorem d16062 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 18 ∨ ¬ v 127 ∨ ¬ v 3 ∨ v 26 ∨ v 69 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b20 : v 20 := u12x0 (d16060 v h) (neg2 b27) (neg2 b18) (neg2 b127) (neg2 b3) b26 b69 b79 b80 (neg2 b25) b123 (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b265 : v 265 := u9x3 (d16040 v h) b8 (neg2 b18) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b225)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b136 : ¬ v 136 := u3x1 h.g45.c6467 (neg2 b265) b21
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b230 : ¬ v 230 := u12x0 (d16061 v h) b285 b2 (neg2 b27) b306 b4 b286 b305 (neg2 b5) (neg2 b77) b26 (neg2 b70)
  have b43 : v 43 := u5x2 h.g37.c4736 b6 (neg2 b127) b194 b230
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d16063 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 27 ∨ ¬ v 127 ∨ ¬ v 3 ∨ v 78 ∨ v 26 ∨ ¬ v 70 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b8 : v 8 := u8x1 (d15247 v h) b80 b78 (neg2 b70) b20 b79 (neg2 b3) (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  exact u8x8 (d15965 v h) (neg2 b127) b29 b10 (neg2 b77) b27 b28 b26 (neg2 b225)

theorem d16064 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15872 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d15969 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u5x0 (d16015 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b3 : v 3 := u6x0 (d16051 v h) b79 (neg2 b225) b33 (neg2 b25) b80
  have b127 : v 127 := u6x1 (d16050 v h) (neg2 b3) b80 (neg2 b25) b33 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b18 : v 18 := u5x0 (d16059 v h) b80 (neg2 b25) b33 (neg2 b225)
  have b27 : ¬ v 27 := u11x0 (d16062 v h) (neg2 b18) (neg2 b127) (neg2 b3) b26 b69 b79 b80 (neg2 b25) b123 (neg2 b225)
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b20 : v 20 := u11x0 (d16063 v h) b27 (neg2 b127) (neg2 b3) b78 b26 (neg2 b70) b79 b80 (neg2 b25) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b265 : v 265 := u9x3 (d16040 v h) b8 (neg2 b18) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b225)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  exact u3x3 h.g45.c6516 (neg2 b271) (neg2 b208) b29

theorem d16065 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 79 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b41 : ¬ v 41 := u7x2 (d15681 v h) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  exact u8x8 (d15740 v h) (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)

theorem d16066 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 127 ∨ v 22 ∨ ¬ v 30 ∨ v 235 ∨ v 18 ∨ ¬ v 26 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b54 : v 54 := u5x3 h.g42.c5609 b22 b127 b46 b235
  exact u4x4 h.g6.c571 (neg2 b26) (neg2 b30) (neg2 b50) (neg2 b54)

theorem d16067 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 22 ∨ v 12 ∨ v 73 ∨ ¬ v 69 ∨ v 27 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 137 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b76 : v 76 := u9x0 (d15816 v h) (neg2 b71) b73 (neg2 b69) b27 (neg2 b3) (neg2 b79) (neg2 b25) b6
  exact u8x8 (d12046 v h) b22 b209 b245 (neg2 b76) b6 b12 (neg2 b71) b137

theorem d16068 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 69 ∨ ¬ v 79 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b27 : ¬ v 27 := u7x0 (d16065 v h) (neg2 b79) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b73 : ¬ v 73 := u3x2 (d15000 v h) b18 (neg2 b74)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b71 : ¬ v 71 := u11x0 (d16067 v h) b22 b12 b73 (neg2 b69) b27 (neg2 b79) (neg2 b3) (neg2 b25) b137 b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b41 : ¬ v 41 := u8x0 (d16066 v h) b127 b22 (neg2 b30) b235 b18 (neg2 b26) (neg2 b25)
  have b43 : v 43 := u9x0 (d15813 v h) (neg2 b26) b127 (neg2 b69) b27 b41 (neg2 b79) (neg2 b25) (neg2 b225)
  have b72 : ¬ v 72 := u10x1 (d15834 v h) (neg2 b26) (neg2 b69) b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b42 : ¬ v 42 := u13x1 (d15822 v h) (neg2 b19) (neg2 b43) (neg2 b26) b72 (neg2 b69) b27 b41 (neg2 b3) (neg2 b79) (neg2 b25) b137 (neg2 b225)
  exact u7x7 (d15815 v h) b71 (neg2 b19) b42 (neg2 b43) b18 b72 b70

theorem d16069 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 79 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b27 : ¬ v 27 := u7x0 (d16065 v h) (neg2 b79) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x2 (d15000 v h) b18 (neg2 b74)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b71 : ¬ v 71 := u11x0 (d16067 v h) b22 b12 b73 (neg2 b69) b27 (neg2 b79) (neg2 b3) (neg2 b25) b137 b6
  have b127 : v 127 := u8x0 (d16068 v h) (neg2 b69) (neg2 b79) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b318 : v 318 := u4x2 h.g50.c6917 (neg2 b82) b317 b319
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b194 : ¬ v 194 := u3x1 h.g49.c6903 (neg2 b318) b34
  have b72 : v 72 := u7x5 (d15821 v h) b71 b34 (neg2 b35) (neg2 b19) b18 b70
  have b199 : v 199 := u5x3 h.g35.c4501 b18 b34 b163 b235
  have b41 : v 41 := u10x4 (d15834 v h) (neg2 b26) (neg2 b72) (neg2 b69) b27 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  exact u17x17 (d15687 v h) (neg2 b72) b227 b119 b155 (neg2 b74) b226 b154 b195 (neg2 b199) b194 (neg2 b158) b197 b42 b4 (neg2 b41) b118 (neg2 b225)

theorem d16070 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b27 : ¬ v 27 := u7x0 (d16065 v h) (neg2 b79) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b69 : ¬ v 69 := u7x0 (d16069 v h) (neg2 b79) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b41 : v 41 := u11x5 (d15852 v h) (neg2 b26) b18 b127 b101 b27 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  exact u8x8 (d15844 v h) b42 b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)

theorem d16071 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 43 ∨ v 265 ∨ v 378 ∨ v 376 ∨ v 85 ∨ v 72 ∨ v 226 ∨ v 154 ∨ v 159 ∨ v 105 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b5 : v 5 := u12x1 (d15880 v h) (neg2 b70) b42 b378 b376 b85 b19 (neg2 b26) (neg2 b3) (neg2 b25) b118 (neg2 b225)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u11x11 (d15716 v h) (neg2 b5) b230 b122 b194 (neg2 b43) (neg2 b220) b71 b72 (neg2 b26) (neg2 b27) (neg2 b225)

theorem d16072 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b41 : ¬ v 41 := u7x2 (d15681 v h) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b69 : v 69 := u7x3 (d15970 v h) (neg2 b3) (neg2 b27) (neg2 b26) (neg2 b25) b33 (neg2 b225)
  have b72 : ¬ v 72 := u8x1 (d15910 v h) (neg2 b27) (neg2 b26) b18 (neg2 b69) (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b79 : ¬ v 79 := u6x0 (d16070 v h) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b43 : v 43 := u10x0 (d15877 v h) b127 (neg2 b27) b72 (neg2 b26) b18 (neg2 b69) (neg2 b25) b33 (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b233 : ¬ v 233 := u10x0 (d15878 v h) (neg2 b43) b189 b19 (neg2 b27) b72 (neg2 b26) b18 (neg2 b69) (neg2 b225)
  have b70 : ¬ v 70 := u17x0 (d16071 v h) (neg2 b43) b265 b378 b376 b85 b72 b226 b154 b159 b105 (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b118 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b71 : v 71 := u10x0 (d15724 v h) b42 (neg2 b43) b72 b5 b70 b18 b189 (neg2 b3) (neg2 b225)
  have b199 : v 199 := u12x0 (d15879 v h) b5 b42 (neg2 b43) b127 b189 b19 b72 b4 b18 (neg2 b3) (neg2 b225)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b10 : v 10 := u4x2 (d15761 v h) b5 (neg2 b199) (neg2 b225)
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b12 : v 12 := u5x2 h.g11.c1159 b6 (neg2 b69) (neg2 b71) b76
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b75 : ¬ v 75 := u5x3 h.g12.c1412 b18 b21 b70 b72
  have b20 : ¬ v 20 := u14x6 (d15928 v h) b42 (neg2 b377) (neg2 b88) b228 b120 b226 b227 b119 b265 b18 (neg2 b3) b118 (neg2 b17)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b8 : v 8 := u5x3 (d15522 v h) (neg2 b101) b20 b111 b105
  have b109 : v 109 := u5x1 (d15233 v h) (neg2 b74) b20 b111 b18
  have b7 : ¬ v 7 := u4x0 h.g0.c20 (neg2 b11) (neg2 b8) (neg2 b12)
  exact u2x2 (d7936 v h) (neg2 b109) b7

theorem d16073 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b69 : v 69 := u7x3 (d15970 v h) (neg2 b3) (neg2 b27) (neg2 b26) (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u7x2 (d15681 v h) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b72 : ¬ v 72 := u8x1 (d15910 v h) (neg2 b27) (neg2 b26) b18 (neg2 b69) (neg2 b25) b33 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b127 : v 127 := u7x0 (d16072 v h) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b43 : v 43 := u11x3 (d15676 v h) (neg2 b127) (neg2 b69) (neg2 b158) b19 (neg2 b27) b18 b4 (neg2 b26) b123 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u11x11 (d15716 v h) (neg2 b5) b230 b122 b194 (neg2 b43) (neg2 b220) b71 b72 (neg2 b26) (neg2 b27) (neg2 b225)

theorem d16074 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 265 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b27 : ¬ v 27 := u6x0 (d16073 v h) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b158 : ¬ v 158 := u11x0 (d15902 v h) b155 b74 (neg2 b70) b265 b27 b154 b18 (neg2 b69) (neg2 b25) (neg2 b225)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b19 : v 19 := u13x11 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b123
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b29 : v 29 := u5x1 h.g15.c1741 b27 b74 b31 (neg2 b80)
  have b73 : v 73 := u5x1 h.g14.c1687 b27 b74 b31 (neg2 b80)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b214 : v 214 := u4x2 h.g30.c3863 (neg2 b216) b213 b215
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  exact u3x3 h.g30.c3854 (neg2 b214) (neg2 b94) b63

theorem d16077 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 77 ∨ ¬ v 74 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  exact u5x5 (d15062 v h) b23 b31 (neg2 b74) (neg2 b80) (neg2 b77)

theorem d16078 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 71 ∨ v 72 ∨ v 70 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  exact u7x7 (d15682 v h) b72 b71 b70 b42 b18 (neg2 b41) (neg2 b17)

theorem d16079 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 41 ∨ v 75 ∨ v 10 ∨ ¬ v 30 ∨ ¬ v 21 ∨ ¬ v 77 ∨ v 73 ∨ ¬ v 106 ∨ v 127 ∨ ¬ v 69 ∨ v 234 ∨ v 27 ∨ v 4 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b42 : v 42 := u14x0 (d15888 v h) b10 (neg2 b21) (neg2 b74) (neg2 b77) b127 b199 b43 b27 b4 b18 (neg2 b69) (neg2 b25) b6
  have b46 : ¬ v 46 := u4x3 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b42)
  have b235 : v 235 := u8x2 (d15812 v h) (neg2 b30) (neg2 b42) b199 (neg2 b26) b127 (neg2 b25) (neg2 b17)
  have b88 : ¬ v 88 := u5x4 h.g18.c2268 b43 b73 b46 b75
  have b233 : v 233 := u4x2 (d12728 v h) (neg2 b235) b231 b234
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  exact u3x3 h.g31.c3977 (neg2 b233) (neg2 b87) b43

theorem d16080 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b27 : ¬ v 27 := u6x0 (d16073 v h) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b79 : ¬ v 79 := u6x0 (d16070 v h) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b70 : ¬ v 70 := u8x0 (d16074 v h) b265 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b109 : v 109 := u5x2 (d15330 v h) (neg2 b101) b111 b18 b27
  have b8 : v 8 := u5x2 (d15533 v h) (neg2 b101) b111 b27 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b14 : ¬ v 14 := u7x0 (d16077 v h) (neg2 b77) (neg2 b74) (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b17)
  have b72 : ¬ v 72 := u5x4 h.g10.c1136 b6 b73 b12 b14
  have b249 : ¬ v 249 := u3x0 h.g32.c4073 (neg2 b69) b14
  have b76 : v 76 := u5x4 h.g11.c1162 b6 (neg2 b69) b12 b14
  have b16 : v 16 := u5x4 h.g11.c1164 b6 (neg2 b69) b12 b14
  have b31 : ¬ v 31 := u7x0 (d12781 v h) (neg2 b76) (neg2 b101) b105 (neg2 b17) b249 (neg2 b25)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b21 : v 21 := u5x1 h.g13.c1500 b20 (neg2 b74) b79 (neg2 b76)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b30 : v 30 := u5x2 h.g15.c1732 b27 (neg2 b77) b31 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b75 : ¬ v 75 := u4x2 (d10805 v h) b24 (neg2 b74) b15
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b71 : ¬ v 71 := u8x6 (d12046 v h) b22 b209 b245 (neg2 b76) b6 b12 b137
  have b5 : v 5 := u4x2 (d7891 v h) b75 b11 b15
  have b41 : ¬ v 41 := u7x0 (d16078 v h) b71 b72 b70 (neg2 b26) (neg2 b25) (neg2 b17)
  have b43 : v 43 := u17x0 (d16079 v h) b41 b75 b10 (neg2 b30) (neg2 b21) (neg2 b77) b73 (neg2 b106) b127 (neg2 b69) b234 b27 b4 (neg2 b26) (neg2 b25) (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b45 : v 45 := u5x1 h.g17.c2222 b42 b70 b71 b72
  have b19 : ¬ v 19 := u7x1 (d15815 v h) b71 b42 (neg2 b43) b18 b72 b70
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b261 : v 261 := u10x0 (d15896 v h) b277 (neg2 b7) (neg2 b2) b127 b20 b4 b18 (neg2 b69) b6
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  exact u2x2 (d12724 v h) (neg2 b267) (neg2 b261)

theorem d16081 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 127 ∨ ¬ v 69 ∨ v 27 ∨ v 4 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b19 : v 19 := u13x11 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b123
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b73 : v 73 := u5x1 h.g14.c1687 b27 b74 b31 (neg2 b80)
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35)
  have b210 : ¬ v 210 := u3x0 h.g29.c3827 (neg2 b83) b38
  have b246 : ¬ v 246 := u3x0 h.g32.c4059 (neg2 b83) b38
  have b174 : ¬ v 174 := u3x0 h.g27.c3595 (neg2 b83) b38
  exact u6x6 (d12537 v h) (neg2 b80) b210 b174 b246 b30 b11

theorem d16082 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b27 : ¬ v 27 := u6x0 (d16073 v h) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b79 : ¬ v 79 := u6x0 (d16070 v h) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b127 : v 127 := u7x0 (d16080 v h) (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b70 : ¬ v 70 := u11x0 (d16081 v h) (neg2 b127) (neg2 b69) b27 b4 b18 (neg2 b3) (neg2 b80) (neg2 b25) b123 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b109 : v 109 := u5x2 (d15330 v h) (neg2 b101) b111 b18 b27
  have b8 : v 8 := u5x2 (d15533 v h) (neg2 b101) b111 b27 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b14 : ¬ v 14 := u7x0 (d16077 v h) (neg2 b77) (neg2 b74) (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b17)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b249 : ¬ v 249 := u3x0 h.g32.c4073 (neg2 b69) b14
  have b76 : v 76 := u5x4 h.g11.c1162 b6 (neg2 b69) b12 b14
  have b16 : v 16 := u5x4 h.g11.c1164 b6 (neg2 b69) b12 b14
  have b31 : ¬ v 31 := u7x0 (d12781 v h) (neg2 b76) (neg2 b101) b105 (neg2 b17) b249 (neg2 b25)
  have b21 : v 21 := u5x1 h.g13.c1500 b20 (neg2 b74) b79 (neg2 b76)
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b30 : v 30 := u5x2 h.g15.c1732 b27 (neg2 b77) b31 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b367 : ¬ v 367 := u2x0 h.g54.c7307 b220
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  exact u3x3 h.g54.c7321 (neg2 b368) (neg2 b248) b22

theorem d16083 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 42 ∨ v 127 ∨ ¬ v 70 ∨ v 198 ∨ v 234 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u8x8 (d15844 v h) b42 b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)

theorem d16085 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 72 ∨ v 74 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  exact u4x4 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d16086 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 155 ∨ v 119 ∨ v 74 ∨ v 27 ∨ v 4 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 118 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b75 : v 75 := u8x0 (d16085 v h) (neg2 b72) b74 b27 (neg2 b3) (neg2 b80) (neg2 b25) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b73 : ¬ v 73 := u6x5 (d12310 v h) b18 b157 (neg2 b75) b155 (neg2 b158)
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d16087 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 127 ∨ v 72 ∨ v 69 ∨ v 198 ∨ v 234 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b71 : v 71 := u7x2 (d15870 v h) (neg2 b41) b18 b72 b69 (neg2 b25) (neg2 b17)
  exact u9x9 (d16083 v h) (neg2 b71) b42 b127 (neg2 b70) b198 b234 (neg2 b26) (neg2 b25) (neg2 b225)

theorem d16088 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 42 ∨ v 41 ∨ v 127 ∨ v 160 ∨ v 234 ∨ v 162 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b233 : v 233 := u8x6 (d15844 v h) b42 b234 b199 (neg2 b26) b18 b127 (neg2 b25)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b87 : ¬ v 87 := u3x1 h.g31.c3977 (neg2 b233) b43
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d16089 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 71 ∨ v 109 ∨ v 127 ∨ v 69 ∨ v 27 ∨ v 111 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b72 : ¬ v 72 := u12x0 (d16086 v h) b155 b119 b74 b27 b4 b18 (neg2 b3) (neg2 b80) (neg2 b25) b118 b6
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b41 : ¬ v 41 := u9x0 (d16087 v h) b127 b72 b69 b198 b234 (neg2 b26) (neg2 b25) (neg2 b225)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b43 : v 43 := u10x0 (d16088 v h) b42 b41 b127 b160 b234 b162 (neg2 b26) (neg2 b25) (neg2 b225)
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  have b5 : v 5 := u12x1 (d15880 v h) (neg2 b70) b42 b378 b376 b85 b19 (neg2 b26) (neg2 b3) (neg2 b25) b118 (neg2 b225)
  have b75 : ¬ v 75 := u15x1 (d15991 v h) b71 (neg2 b43) (neg2 b22) (neg2 b5) b378 b376 b85 b265 b4 (neg2 b3) b18 b69 b118 (neg2 b225)
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b7 : v 7 := u7x3 (d15293 v h) b265 b10 b21 b18 b27 b276
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  exact u14x14 (d15985 v h) b10 (neg2 b7) b11 b75 b313 (neg2 b266) (neg2 b8) (neg2 b78) b265 b27 (neg2 b3) (neg2 b70) (neg2 b25) (neg2 b225)

theorem d16090 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 42 ∨ v 41 ∨ v 109 ∨ v 127 ∨ ¬ v 70 ∨ v 234 ∨ v 162 ∨ v 111 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b107 : ¬ v 107 := u8x3 (d16044 v h) b43 b162 b41 b159 b265 b160 (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b31 : ¬ v 31 := u9x2 (d15238 v h) b127 b235 (neg2 b42) (neg2 b26) b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b271 : ¬ v 271 := u3x0 h.g46.c6518 (neg2 b216) b31
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b269 : v 269 := u5x3 (d10668 v h) b267 b20 b265 b271
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  exact u2x2 h.g45.c6496 (neg2 b269) b132

theorem d16091 (v : Nat → Prop) (h : Inputs v) : v 105 ∨ ¬ v 43 ∨ ¬ v 42 ∨ v 71 ∨ v 378 ∨ v 376 ∨ v 85 ∨ v 265 ∨ v 72 ∨ v 69 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 126 ∨ v 4 ∨ v 18 ∨ ¬ v 3 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : ¬ v 105 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b5 : ¬ v 5 := u14x3 (d15993 v h) b105 (neg2 b43) (neg2 b22) b378 b376 b85 b265 b4 (neg2 b3) b18 b69 b118 (neg2 b225)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b19 : v 19 := u13x11 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b123
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b38 : ¬ v 38 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35)
  have b34 : ¬ v 34 := u4x0 h.g7.c624 (neg2 b35) (neg2 b42) (neg2 b43)
  exact u5x5 h.g15.c1861 b34 b69 b38 b71 b72

theorem d16092 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 109 ∨ v 127 ∨ v 69 ∨ v 27 ∨ v 111 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b72 : ¬ v 72 := u12x0 (d16086 v h) b155 b119 b74 b27 b4 b18 (neg2 b3) (neg2 b80) (neg2 b25) b118 b6
  have b41 : ¬ v 41 := u9x0 (d16087 v h) b127 b72 b69 b198 b234 (neg2 b26) (neg2 b25) (neg2 b225)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b42 : v 42 := u13x0 (d16089 v h) b71 b109 b127 b69 b27 b111 (neg2 b26) (neg2 b3) (neg2 b80) (neg2 b25) b118 (neg2 b225)
  have b43 : v 43 := u13x0 (d16090 v h) (neg2 b42) b41 b109 b127 (neg2 b70) b234 b162 b111 (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b105 : v 105 := u19x0 (d16091 v h) (neg2 b43) (neg2 b42) b71 b378 b376 b85 b265 b72 b69 b198 b234 b162 b126 b4 b18 (neg2 b3) b81 (neg2 b225)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b75 : ¬ v 75 := u15x1 (d15991 v h) b71 (neg2 b43) (neg2 b22) (neg2 b5) b378 b376 b85 b265 b4 (neg2 b3) b18 b69 b118 (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d16093 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u6x0 (d16073 v h) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u6x0 (d16082 v h) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b72 : ¬ v 72 := u12x0 (d16086 v h) b155 b119 b74 b27 b4 b18 (neg2 b3) (neg2 b80) (neg2 b25) b118 b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b79 : ¬ v 79 := u6x0 (d16070 v h) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u7x0 (d15977 v h) b127 (neg2 b26) b69 (neg2 b25) b33 (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b41 : ¬ v 41 := u9x0 (d16087 v h) b127 b72 b69 b198 b234 (neg2 b26) (neg2 b25) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b71 : v 71 := u12x0 (d16092 v h) b109 b127 b69 b27 b111 (neg2 b26) (neg2 b3) (neg2 b80) (neg2 b25) b81 (neg2 b225)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b42 : v 42 := u9x1 (d16083 v h) (neg2 b71) b127 (neg2 b70) b198 b234 (neg2 b26) (neg2 b25) (neg2 b225)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b43 : v 43 := u13x0 (d16090 v h) (neg2 b42) b41 b109 b127 (neg2 b70) b234 b162 b111 (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  exact u12x12 (d15849 v h) b199 (neg2 b43) (neg2 b26) b18 b127 (neg2 b5) b160 b233 b161 b159 (neg2 b25) b6

theorem d16094 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 42 ∨ v 41 ∨ v 223 ∨ ¬ v 125 ∨ ¬ v 127 ∨ v 69 ∨ v 27 ∨ v 4 ∨ ¬ v 26 ∨ ¬ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b71 : ¬ v 71 := u3x1 h.g23.c3277 (neg2 b125) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b87 : ¬ v 87 := u3x1 h.g24.c3280 (neg2 b125) b43
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b230 : v 230 := u5x4 h.g36.c4709 b6 b122 b43 b194
  have b59 : v 59 := u5x4 h.g37.c4711 b6 b122 b43 b194
  have b235 : ¬ v 235 := u5x4 h.g37.c4737 b6 (neg2 b127) b43 b194
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b34 : v 34 := u5x1 h.g35.c4511 b18 (neg2 b158) b199 (neg2 b230)
  have b19 : ¬ v 19 := u9x4 (d11961 v h) (neg2 b5) b156 b4 (neg2 b59) (neg2 b58) (neg2 b158) b69 b71
  have b29 : ¬ v 29 := u8x0 (d15861 v h) (neg2 b34) b235 b199 (neg2 b26) b163 (neg2 b25) (neg2 b17)
  have b75 : ¬ v 75 := u3x1 h.g23.c3278 (neg2 b125) b19
  exact u5x5 h.g15.c1735 b27 b29 b74 b75 (neg2 b80)

theorem d16095 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 223 ∨ ¬ v 125 ∨ ¬ v 127 ∨ v 72 ∨ v 69 ∨ v 27 ∨ v 4 ∨ ¬ v 26 ∨ ¬ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : ¬ v 71 := u3x1 h.g23.c3277 (neg2 b125) b6
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b41 : ¬ v 41 := u7x0 (d15870 v h) b18 b71 b72 b69 (neg2 b25) (neg2 b17)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b43 : v 43 := u13x0 (d16094 v h) b42 b41 b223 (neg2 b125) (neg2 b127) b69 b27 b4 (neg2 b26) (neg2 b80) (neg2 b25) (neg2 b225)
  have b2 : v 2 := u7x1 (d15736 v h) b71 (neg2 b5) b42 (neg2 b43) b72 b69
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  have b59 : ¬ v 59 := u7x0 (d10877 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b51 : ¬ v 51 := u7x0 (d10878 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b75 : ¬ v 75 := u3x1 h.g23.c3278 (neg2 b125) b19
  have b95 : ¬ v 95 := u3x1 h.g24.c3282 (neg2 b125) b59
  have b91 : ¬ v 91 := u3x1 h.g24.c3281 (neg2 b125) b51
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b73 : v 73 := u5x1 h.g14.c1681 b27 b74 b75 (neg2 b80)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b34 : v 34 := u5x1 h.g35.c4519 b18 b42 b199 b235
  exact u8x8 (d15861 v h) (neg2 b29) (neg2 b34) b235 b199 (neg2 b26) b163 (neg2 b25) (neg2 b17)

theorem d16096 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ ¬ v 42 ∨ v 41 ∨ ¬ v 158 ∨ ¬ v 125 ∨ ¬ v 5 ∨ v 69 ∨ v 27 ∨ v 4 ∨ v 18 ∨ ¬ v 26 ∨ ¬ v 80 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : ¬ v 71 := u3x1 h.g23.c3277 (neg2 b125) b6
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b115 : v 115 := u6x2 (d15332 v h) (neg2 b88) b33 b223 b41 (neg2 b225)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b29 : ¬ v 29 := u4x1 h.g6.c542 (neg2 b26) (neg2 b42) (neg2 b45)
  have b61 : ¬ v 61 := u4x3 h.g8.c738 (neg2 b42) (neg2 b45) (neg2 b58)
  have b75 : v 75 := u5x3 h.g15.c1735 b27 b29 b74 (neg2 b80)
  have b31 : v 31 := u5x3 h.g15.c1741 b27 b29 b74 (neg2 b80)
  have b19 : v 19 := u3x2 h.g23.c3278 (neg2 b125) (neg2 b75)
  have b63 : ¬ v 63 := u4x3 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58)
  have b59 : ¬ v 59 := u9x3 (d11961 v h) (neg2 b5) b156 b4 (neg2 b19) (neg2 b58) (neg2 b158) b69 b71
  exact u5x5 h.g21.c2959 b59 b61 b74 b63 b76

theorem d16097 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u6x0 (d16073 v h) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b69 : ¬ v 69 := u6x0 (d16082 v h) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b72 : ¬ v 72 := u12x0 (d16086 v h) b155 b119 b74 b27 b4 b18 (neg2 b3) (neg2 b80) (neg2 b25) b118 b6
  have b127 : v 127 := u6x0 (d16093 v h) (neg2 b26) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b71 : ¬ v 71 := u3x1 h.g23.c3277 (neg2 b125) b6
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b41 : ¬ v 41 := u7x0 (d15870 v h) b18 b71 b72 b69 (neg2 b25) (neg2 b17)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b42 : v 42 := u12x0 (d16095 v h) b223 (neg2 b125) (neg2 b127) b72 b69 b27 b4 (neg2 b26) (neg2 b80) (neg2 b25) (neg2 b225)
  have b87 : v 87 := u14x0 (d16096 v h) (neg2 b42) b41 (neg2 b158) (neg2 b125) (neg2 b5) b69 b27 b4 b18 (neg2 b26) (neg2 b80) b33 (neg2 b225)
  have b43 : v 43 := u3x2 h.g24.c3280 (neg2 b125) (neg2 b87)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b138 : ¬ v 138 := u3x0 h.g24.c3363 (neg2 b87) b46
  have b212 : ¬ v 212 := u3x1 h.g52.c7164 (neg2 b349) b46
  have b248 : ¬ v 248 := u5x4 h.g41.c5523 b12 b122 b46 b194
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d16098 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 14 ∨ v 76 ∨ v 74 ∨ v 72 ∨ v 71 ∨ ¬ v 27 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b73 : v 73 := u5x1 h.g18.c2255 b43 b74 b47 b76
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b29 : ¬ v 29 := u4x1 h.g6.c536 (neg2 b25) (neg2 b41) (neg2 b45)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  exact u5x5 h.g14.c1672 b26 b29 b30 b71 (neg2 b80)

theorem d16099 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 154 ∨ v 179 ∨ v 215 ∨ v 251 ∨ ¬ v 14 ∨ ¬ v 75 ∨ v 101 ∨ ¬ v 70 ∨ v 18 ∨ v 26 ∨ ¬ v 80 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b119 : v 119 := u8x2 (d15425 v h) (neg2 b75) b18 b155 (neg2 b80) b118 b26 b154
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b82 : v 82 := u2x1 h.g23.c3234 (neg2 b119)
  have b4 : v 4 := u3x2 h.g23.c3236 (neg2 b119) (neg2 b70)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b214 : ¬ v 214 := u3x0 h.g30.c3852 (neg2 b82) b39
  have b250 : ¬ v 250 := u3x0 h.g32.c4084 (neg2 b82) b39
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d16100 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 222 ∨ v 114 ∨ v 41 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g30.c3910 (neg2 b223) (neg2 b83) b33

theorem d16101 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 88 ∨ ¬ v 45 ∨ v 41 ∨ v 156 ∨ ¬ v 107 ∨ v 71 ∨ v 160 ∨ ¬ v 27 ∨ v 159 ∨ v 26 ∨ ¬ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b22 : v 22 := u11x3 (d15782 v h) b161 b88 b265 b160 b162 b156 b159 b154 b322 b320
  have b43 : v 43 := u8x0 (d16044 v h) b162 b41 (neg2 b107) b159 b265 b160 (neg2 b225)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  exact u5x5 h.g14.c1672 b26 b29 b30 b71 (neg2 b80)

theorem d16102 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 27 ∨ ¬ v 69 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b72 : ¬ v 72 := u5x1 (d15697 v h) (neg2 b70) (neg2 b69) b19 b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b41 : ¬ v 41 := u13x0 (d16098 v h) (neg2 b14) b76 b74 b72 b71 (neg2 b27) b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b86 : v 86 := u13x0 (d16099 v h) b154 b179 b215 b251 (neg2 b14) (neg2 b75) b101 (neg2 b70) b18 b26 (neg2 b80) b118
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b321 : v 321 := u4x2 h.g50.c6942 (neg2 b86) b320 b322
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  have b88 : ¬ v 88 := u6x0 (d16100 v h) b222 b114 b41 b33 (neg2 b225)
  have b155 : v 155 := u7x2 (d15213 v h) b88 b156 b160 b161 b18 b85
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b265 : v 265 := u14x0 (d16101 v h) b88 (neg2 b45) b41 b156 (neg2 b107) b71 b160 (neg2 b27) b159 b26 (neg2 b80) (neg2 b25) (neg2 b225)
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b250 : ¬ v 250 := u3x0 h.g32.c4085 (neg2 b86) b47
  have b216 : ¬ v 216 := u3x1 h.g50.c6932 (neg2 b321) b47
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b252 : v 252 := u2x1 h.g51.c7083 (neg2 b340)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b249 : v 249 := u4x1 h.g33.c4095 (neg2 b252) b250 b251
  have b59 : v 59 := u3x2 h.g22.c3150 (neg2 b107) (neg2 b95)
  have b93 : v 93 := u2x1 h.g32.c4071 (neg2 b249)
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  exact u2x2 (d7931 v h) (neg2 b93) b57

theorem d16103 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 43 ∨ ¬ v 41 ∨ v 70 ∨ v 19 ∨ ¬ v 69 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b71 : v 71 := u7x0 (d15923 v h) b72 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b79 : ¬ v 79 := u11x8 (d15695 v h) b70 b72 (neg2 b69) b18 b43 b26 (neg2 b41) (neg2 b3) (neg2 b25) (neg2 b225)
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b20 : v 20 := u5x2 (d15233 v h) (neg2 b74) b109 b111 b18
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b75 : v 75 := u8x0 (d10763 v h) b76 b43 (neg2 b41) b73 (neg2 b69) b6 (neg2 b3)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b236 : ¬ v 236 := u4x1 (d10932 v h) (neg2 b69) (neg2 b20) (neg2 b17)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b21 : v 21 := u5x1 h.g12.c1412 b18 b70 (neg2 b75) b72
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b130 : ¬ v 130 := u3x0 h.g24.c3310 (neg2 b71) b8
  have b238 : ¬ v 238 := u3x0 h.g31.c4006 (neg2 b71) b8
  have b202 : ¬ v 202 := u3x0 h.g29.c3774 (neg2 b71) b8
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  exact u5x5 h.g41.c5359 b29 b132 b45 b204 b240

theorem d16104 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 76 ∨ v 70 ∨ v 18 ∨ v 26 ∨ ¬ v 80 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : v 29 := u5x1 h.g14.c1654 b26 b70 b71 (neg2 b80)
  have b21 : v 21 := u5x1 h.g12.c1410 b18 b70 b71 (neg2 b76)
  exact u4x4 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d16105 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 70 ∨ v 19 ∨ ¬ v 69 ∨ v 18 ∨ v 26 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b71 : v 71 := u8x0 (d16104 v h) (neg2 b76) b70 b18 b26 (neg2 b80) (neg2 b25) (neg2 b17)
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  exact u13x13 (d15347 v h) (neg2 b76) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159

theorem d16106 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 70 ∨ ¬ v 27 ∨ ¬ v 69 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b76 : ¬ v 76 := u10x0 (d16105 v h) b70 b19 (neg2 b69) b18 b26 (neg2 b80) (neg2 b25) b123 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b75 : v 75 := u8x0 (d10763 v h) b76 b43 (neg2 b41) b73 (neg2 b69) b6 (neg2 b3)
  have b72 : v 72 := u13x0 (d16103 v h) b43 (neg2 b41) b70 b19 (neg2 b69) b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) b81 (neg2 b225)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b235 : v 235 := u12x1 (d11734 v h) (neg2 b69) b197 b161 b125 b198 b126 b162 b160 b124 b196 b6
  exact u4x4 (d12728 v h) (neg2 b235) b231 b233 b234

theorem d16107 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 207 ∨ v 205 ∨ v 162 ∨ v 10 ∨ v 21 ∨ ¬ v 29 ∨ v 160 ∨ v 119 ∨ ¬ v 27 ∨ v 159 ∨ v 121 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b206 : v 206 := u4x2 h.g29.c3813 (neg2 b208) b205 b207
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b37 : v 37 := u3x2 h.g29.c3802 (neg2 b206) (neg2 b83)
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d16108 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 154 ∨ v 350 ∨ v 348 ∨ v 70 ∨ ¬ v 27 ∨ v 159 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b29 : v 29 := u5x1 h.g14.c1654 b26 b70 b71 (neg2 b80)
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b265 : v 265 := u14x0 (d16107 v h) b207 b205 b162 b10 b21 (neg2 b29) b160 b119 (neg2 b27) b159 b121 b118 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b43 : v 43 := u3x2 h.g24.c3280 (neg2 b125) (neg2 b87)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  exact u3x3 h.g52.c7163 (neg2 b349) (neg2 b208) b45

theorem d16109 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 69 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b70 : ¬ v 70 := u8x0 (d16102 v h) (neg2 b27) (neg2 b69) b18 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b41 : ¬ v 41 := u11x0 (d16106 v h) b70 (neg2 b27) (neg2 b69) b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) b81 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b79 : ¬ v 79 := u7x0 (d14913 v h) b155 b119 b154 b118 b26 (neg2 b80)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u5x2 (d15233 v h) (neg2 b74) b109 b111 b18
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b236 : ¬ v 236 := u4x1 (d10932 v h) (neg2 b69) (neg2 b20) (neg2 b17)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b71 : v 71 := u14x0 (d16108 v h) b154 b350 b348 b70 (neg2 b27) b159 b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) b81 (neg2 b225)
  have b166 : ¬ v 166 := u3x0 h.g26.c3542 (neg2 b71) b8
  have b130 : ¬ v 130 := u3x0 h.g24.c3310 (neg2 b71) b8
  have b238 : ¬ v 238 := u3x0 h.g31.c4006 (neg2 b71) b8
  have b202 : ¬ v 202 := u3x0 h.g29.c3774 (neg2 b71) b8
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  have b204 : v 204 := u10x4 (d12972 v h) (neg2 b78) b28 b167 b239 b166 b238 b236 b164 b132
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d16110 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 74 ∨ ¬ v 70 ∨ v 27 ∨ ¬ v 69 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 137 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b31 : v 31 := u5x3 h.g15.c1741 b27 b29 b74 (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b173 : ¬ v 173 := u3x0 h.g27.c3584 (neg2 b69) b12
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b76 : v 76 := u5x4 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b14
  exact u8x8 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245 (neg2 b76)

theorem d16111 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 19 ∨ v 74 ∨ ¬ v 70 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b47 : v 47 := u5x3 h.g18.c2309 b43 b45 b74 b76
  exact u4x4 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41) (neg2 b47)

theorem d16112 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 27 ∨ ¬ v 69 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b19 : v 19 := u13x11 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b123
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b29 : v 29 := u11x0 (d16110 v h) b74 (neg2 b70) b27 (neg2 b69) b26 (neg2 b3) (neg2 b80) (neg2 b25) b137 (neg2 b225)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b41 : ¬ v 41 := u9x0 (d16111 v h) (neg2 b29) (neg2 b19) b74 (neg2 b70) (neg2 b69) (neg2 b3) (neg2 b25) (neg2 b225)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b4 : v 4 := u9x1 (d15426 v h) b18 (neg2 b80) b101 b118 b111 b26 b27 b154
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b73 : v 73 := u5x1 h.g14.c1687 b27 b74 b31 (neg2 b80)
  have b86 : v 86 := u13x0 (d16099 v h) b154 b179 b215 b251 (neg2 b14) (neg2 b75) b101 (neg2 b70) b18 b26 (neg2 b80) b118
  have b249 : ¬ v 249 := u3x0 h.g32.c4074 (neg2 b73) b23
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b321 : v 321 := u4x2 h.g50.c6942 (neg2 b86) b320 b322
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  have b142 : ¬ v 142 := u3x0 h.g25.c3388 (neg2 b86) b47
  have b250 : ¬ v 250 := u3x0 h.g32.c4085 (neg2 b86) b47
  have b216 : ¬ v 216 := u3x1 h.g50.c6932 (neg2 b321) b47
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b180 : v 180 := u4x1 h.g42.c5747 b144 b216 b252
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b266 : ¬ v 266 := u3x0 h.g45.c6477 (neg2 b180) b23
  have b158 : ¬ v 158 := u3x1 h.g51.c7069 (neg2 b338) b18
  have b265 : v 265 := u6x0 (d12257 v h) b266 b276 b273 b10 b21
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d16113 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b27 : ¬ v 27 := u7x0 (d16109 v h) (neg2 b69) b18 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b70 : ¬ v 70 := u10x0 (d16112 v h) b27 (neg2 b69) b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) b81 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b111 : v 111 := u5x1 (d15330 v h) (neg2 b101) b109 b18 b27
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b154 : v 154 := u7x3 (d14913 v h) (neg2 b79) b155 b119 b118 b26 (neg2 b80)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b4 : v 4 := u3x2 h.g25.c3460 (neg2 b154) (neg2 b69)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b42 : v 42 := u3x2 h.g22.c3099 (neg2 b101) (neg2 b85)
  exact u4x4 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41) (neg2 b42)

theorem d16114 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 27 ∨ v 69 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b76 : ¬ v 76 := u5x4 h.g12.c1374 b18 b69 b22 b71
  have b75 : ¬ v 75 := u7x5 (d11173 v h) b22 b18 b11 b176 b69 b12
  have b45 : v 45 := u5x1 h.g18.c2321 b43 b46 b75 b76
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  exact u4x4 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41) (neg2 b45)

theorem d16115 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 27 ∨ v 69 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b5 : v 5 := u8x0 (d16016 v h) b18 b19 b26 b69 (neg2 b25) b123 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b71 : v 71 := u11x0 (d16114 v h) (neg2 b41) (neg2 b5) (neg2 b27) b69 b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b225)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b159 : ¬ v 159 := u4x0 (d15685 v h) (neg2 b105) (neg2 b41) (neg2 b17)
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b10 : v 10 := u5x1 h.g11.c1168 b6 b74 (neg2 b71) b76
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b47 : v 47 := u5x3 h.g18.c2309 b43 b45 b74 b76
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  have b249 : ¬ v 249 := u3x0 h.g32.c4074 (neg2 b73) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d16116 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 267 ∨ v 21 ∨ v 112 ∨ ¬ v 73 ∨ ¬ v 24 ∨ v 176 ∨ v 11 ∨ v 12 ∨ ¬ v 72 ∨ v 41 ∨ v 19 ∨ v 101 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b79 : ¬ v 79 := u12x8 (d15804 v h) b267 b265 (neg2 b72) (neg2 b70) b26 b19 b41 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b362 : ¬ v 362 := u3x0 h.g54.c7269 (neg2 b163) b6
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b20 : v 20 := u3x2 h.g22.c3163 (neg2 b109) (neg2 b73)
  have b148 : ¬ v 148 := u3x1 h.g45.c6437 (neg2 b261) b16
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b361 : ¬ v 361 := u2x0 h.g53.c7258 b148
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b363 : ¬ v 363 := u2x0 h.g54.c7274 b220
  have b364 : ¬ v 364 := u3x0 h.g54.c7288 (neg2 b248) b12
  exact u5x5 h.g54.c7290 (neg2 b72) b361 b362 b363 b364

theorem d16117 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 125 ∨ v 155 ∨ ¬ v 72 ∨ v 75 ∨ ¬ v 225 ∨ v 101 ∨ v 43 ∨ v 41 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b156 : v 156 := u11x7 (d15810 v h) b43 b155 b75 (neg2 b125) (neg2 b127) (neg2 b72) b101 b41 (neg2 b3) (neg2 b225)
  have b87 : ¬ v 87 := u3x1 h.g24.c3280 (neg2 b125) b43
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d16118 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 155 ∨ v 21 ∨ v 75 ∨ ¬ v 24 ∨ v 176 ∨ v 11 ∨ v 12 ∨ ¬ v 72 ∨ v 41 ∨ v 19 ∨ v 101 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b73 : v 73 := u5x1 h.g10.c1121 b6 (neg2 b70) b75 (neg2 b72)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b267 : ¬ v 267 := u8x0 (d15523 v h) b157 b154 b155 b196 b43 b198 b195
  have b265 : v 265 := u17x0 (d16116 v h) b267 b21 b112 (neg2 b73) (neg2 b24) b176 b11 b12 (neg2 b72) b41 b19 b101 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  exact u10x10 (d16117 v h) (neg2 b127) (neg2 b125) b155 (neg2 b72) b75 (neg2 b225) b101 b43 b41 (neg2 b3)

theorem d16119 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 27 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u6x0 (d16113 v h) b18 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u10x0 (d16115 v h) (neg2 b27) b69 b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) b81 (neg2 b225)
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b5 : v 5 := u8x0 (d16016 v h) b18 b19 b26 b69 (neg2 b25) b123 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b24 : v 24 := u5x4 h.g12.c1375 b18 b69 b22 b71
  have b75 : ¬ v 75 := u7x5 (d11173 v h) b22 b18 b11 b176 b69 b12
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b73 : v 73 := u5x1 h.g10.c1121 b6 (neg2 b70) b75 (neg2 b72)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b155 : ¬ v 155 := u6x0 (d15809 v h) (neg2 b10) b101 b41 b33 (neg2 b225)
  have b43 : v 43 := u16x0 (d16118 v h) b155 b21 b75 (neg2 b24) b176 b11 b12 (neg2 b72) b41 b19 b101 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b42 : ¬ v 42 := u7x2 (d15798 v h) (neg2 b5) (neg2 b43) b12 (neg2 b30) (neg2 b27) (neg2 b225)
  exact u14x14 (d16035 v h) b22 b71 (neg2 b72) b42 (neg2 b73) (neg2 b43) (neg2 b5) b18 (neg2 b27) (neg2 b3) b26 b69 (neg2 b25) (neg2 b225)

theorem d16120 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 155 ∨ ¬ v 71 ∨ v 41 ∨ v 19 ∨ v 74 ∨ ¬ v 70 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b10 : v 10 := u5x1 h.g11.c1168 b6 b74 (neg2 b71) b76
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : ¬ v 127 := u17x12 (d16053 v h) (neg2 b71) b155 b21 (neg2 b10) b199 b43 b19 b74 b18 b159 b350 b348 b154 (neg2 b70) b123 (neg2 b225)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b20 : v 20 := u5x1 (d10668 v h) b267 b265 b269 b271
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b166 : ¬ v 166 := u3x0 h.g26.c3542 (neg2 b71) b8
  exact u5x5 h.g26.c3556 (neg2 b168) b164 b165 b166 b167

theorem d16121 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 112 ∨ ¬ v 71 ∨ v 69 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b79 : ¬ v 79 := u5x3 h.g14.c1621 b26 b69 b30 (neg2 b80)
  have b77 : ¬ v 77 := u7x6 (d15252 v h) (neg2 b80) b174 b246 b210 b138 b30
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d16122 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 22 ∨ ¬ v 43 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 27 ∨ v 69 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b23 : v 23 := u5x3 h.g12.c1406 b18 (neg2 b73) b22 b72
  have b42 : v 42 := u12x2 (d16032 v h) b22 b72 (neg2 b73) (neg2 b43) b18 (neg2 b27) (neg2 b3) b26 b69 (neg2 b25) (neg2 b225)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1624 b26 b69 b31 (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  exact u7x7 (d15798 v h) (neg2 b5) (neg2 b43) (neg2 b42) b12 (neg2 b30) (neg2 b27) (neg2 b225)

theorem d16123 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : ¬ v 69 := u6x0 (d16113 v h) b18 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b5 : v 5 := u8x0 (d16016 v h) b18 b19 b26 b69 (neg2 b25) b123 (neg2 b225)
  have b41 : ¬ v 41 := u10x0 (d16115 v h) (neg2 b27) b69 b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) b81 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b71 : v 71 := u7x0 (d16119 v h) (neg2 b27) b18 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b10 : v 10 := u5x1 h.g11.c1168 b6 b74 (neg2 b71) b76
  have b155 : ¬ v 155 := u6x0 (d15809 v h) (neg2 b10) b101 b41 b33 (neg2 b225)
  have b43 : v 43 := u14x0 (d16120 v h) b155 (neg2 b71) b41 b19 b74 (neg2 b70) b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) b123 (neg2 b225)
  have b22 : ¬ v 22 := u9x0 (d16121 v h) b112 (neg2 b71) b69 b26 (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b17)
  have b72 : v 72 := u13x0 (d16122 v h) b22 (neg2 b43) (neg2 b73) (neg2 b5) (neg2 b27) b69 b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d16124 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 41 ∨ v 27 ∨ v 69 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b24 : v 24 := u5x4 h.g12.c1375 b18 b69 b22 b71
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b42 : v 42 := u5x0 h.g17.c2188 b69 b46 b71 b48
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  exact u12x12 (d16086 v h) (neg2 b72) b155 b119 b74 b27 b4 b18 (neg2 b3) (neg2 b80) (neg2 b25) b118 b6

theorem d16125 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 27 ∨ v 69 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b71 : v 71 := u11x0 (d16124 v h) (neg2 b41) b27 b69 b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) b118 (neg2 b225)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b159 : ¬ v 159 := u4x0 (d15685 v h) (neg2 b105) (neg2 b41) (neg2 b17)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b22 : ¬ v 22 := u9x0 (d16121 v h) b112 (neg2 b71) b69 b26 (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b17)
  exact u5x5 h.g42.c5585 b22 b127 b163 b199 b235

theorem d16126 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 267 ∨ ¬ v 75 ∨ v 159 ∨ v 162 ∨ v 126 ∨ v 160 ∨ v 124 ∨ v 123 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d16127 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 247 ∨ v 139 ∨ v 211 ∨ ¬ v 75 ∨ v 22 ∨ v 12 ∨ v 137 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inl z))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  exact u10x10 (d11808 v h) b22 b139 b211 b247 (neg2 b75) b6 b209 b245 b12 b137

theorem d16128 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 27 ∨ v 69 ∨ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 137 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b75 : v 75 := u8x0 (d16085 v h) (neg2 b72) b74 b27 (neg2 b3) (neg2 b80) (neg2 b25) b6
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b73 : ¬ v 73 := u9x0 (d16127 v h) b247 b139 b211 (neg2 b75) b22 b12 b137 b6
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d16129 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b69 : ¬ v 69 := u6x0 (d16113 v h) b18 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b27 : ¬ v 27 := u6x0 (d16123 v h) b18 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b41 : ¬ v 41 := u10x0 (d16125 v h) b27 b69 b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) b81 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b71 : v 71 := u10x0 (d16128 v h) b27 b69 b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) b137 (neg2 b225)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b22 : ¬ v 22 := u9x0 (d16121 v h) b112 (neg2 b71) b69 b26 (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b17)
  exact u5x5 h.g42.c5585 b22 b127 b163 b199 b235

theorem d16130 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 43 ∨ ¬ v 41 ∨ v 19 ∨ ¬ v 69 ∨ v 4 ∨ v 157 ∨ ¬ v 3 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u7x5 (d11410 v h) b6 (neg2 b70) b198 b19 b195 b105
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d16131 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 71 ∨ ¬ v 27 ∨ ¬ v 69 ∨ ¬ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b70 : ¬ v 70 := u10x0 (d16130 v h) b43 (neg2 b41) b19 (neg2 b69) b4 b157 (neg2 b3) b123 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b29 : v 29 := u5x1 h.g14.c1654 b26 b70 b71 (neg2 b80)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b72 : v 72 := u5x4 h.g17.c2222 b42 b45 b70 b71
  have b88 : ¬ v 88 := u5x4 h.g17.c2223 b42 b45 b70 b71
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d16132 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 345 ∨ v 224 ∨ v 31 ∨ v 125 ∨ ¬ v 107 ∨ v 155 ∨ v 119 ∨ v 124 ∨ v 41 ∨ v 154 ∨ v 26 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b120 : v 120 := u8x1 (d12277 v h) (neg2 b80) b156 b119 b155 b154 b26 b118
  have b261 : v 261 := u10x0 (d15749 v h) b125 b155 b124 b267 b43 b156 b154 b123 b6
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b216 : v 216 := u2x1 h.g52.c7133 (neg2 b346)
  have b86 : ¬ v 86 := u3x1 h.g30.c3903 (neg2 b222) b41
  have b271 : ¬ v 271 := u3x0 h.g46.c6518 (neg2 b216) b31
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b20 : v 20 := u5x1 (d10668 v h) b267 b265 b269 b271
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  exact u5x5 h.g26.c3556 (neg2 b168) b164 b165 b166 b167

theorem d16133 (v : Nat → Prop) (h : Inputs v) : v 267 ∨ v 265 ∨ ¬ v 43 ∨ v 345 ∨ v 77 ∨ v 224 ∨ v 31 ∨ v 161 ∨ ¬ v 107 ∨ v 79 ∨ v 119 ∨ v 160 ∨ v 41 ∨ ¬ v 27 ∨ v 159 ∨ v 26 ∨ ¬ v 80 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : ¬ v 267 := fun z => rejected (Or.inl z)
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b44 : v 44 := u5x0 h.g18.c2331 b77 b78 b79 (neg2 b88)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b28 : ¬ v 28 := u4x1 h.g6.c546 (neg2 b27) (neg2 b43) (neg2 b44)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b216 : v 216 := u2x1 h.g52.c7133 (neg2 b346)
  have b86 : ¬ v 86 := u3x1 h.g30.c3903 (neg2 b222) b41
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b271 : ¬ v 271 := u3x0 h.g46.c6518 (neg2 b216) b31
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  exact u2x2 h.g45.c6504 (neg2 b270) b168

theorem d16134 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 23 ∨ v 155 ∨ v 350 ∨ v 348 ∨ v 154 ∨ v 157 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b349 : ¬ v 349 := u2x0 h.g52.c7158 b216
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d16136 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 224 ∨ v 31 ∨ v 23 ∨ v 125 ∨ ¬ v 107 ∨ v 155 ∨ v 119 ∨ v 124 ∨ v 41 ∨ v 154 ∨ v 26 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b267 : ¬ v 267 := u7x0 (d16134 v h) b23 b155 b350 b348 b154 b157
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b345 : v 345 := u15x1 (d16132 v h) b43 b224 b31 b125 (neg2 b107) b155 b119 b124 b41 b154 b26 (neg2 b25) b33 (neg2 b225)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b180 : v 180 := u2x1 h.g52.c7125 (neg2 b345)
  have b261 : v 261 := u10x0 (d15749 v h) b125 b155 b124 b267 b43 b156 b154 b123 b6
  have b266 : ¬ v 266 := u3x0 h.g45.c6477 (neg2 b180) b23
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  exact u2x2 h.g45.c6463 (neg2 b265) b127

theorem d16137 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ ¬ v 70 ∨ v 71 ∨ ¬ v 27 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u5x0 (d16129 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u11x0 (d16131 v h) b71 (neg2 b27) (neg2 b69) (neg2 b18) b26 (neg2 b3) (neg2 b80) (neg2 b25) b123 (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b224 : ¬ v 224 := u11x0 (d15227 v h) b33 b23 b155 b124 b160 b125 b161 b123 b350 b41
  have b43 : v 43 := u15x0 (d16136 v h) b224 b31 b23 b125 (neg2 b107) b155 b119 b124 b41 b154 b26 (neg2 b25) b33 (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b267 : ¬ v 267 := u7x0 (d16134 v h) b23 b155 b350 b348 b154 b157
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b77 : v 77 := u19x4 (d16133 v h) b267 b265 (neg2 b43) b345 b224 b31 b161 (neg2 b107) b79 b119 b160 b41 (neg2 b27) b159 b26 (neg2 b80) b33 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b139 : ¬ v 139 := u3x0 h.g24.c3371 (neg2 b88) b46
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  exact u10x10 (d11808 v h) b22 b139 b211 b247 (neg2 b75) b6 b209 b245 b12 b137

theorem d16138 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 71 ∨ ¬ v 27 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b18 : v 18 := u5x0 (d16129 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u11x0 (d16131 v h) b71 (neg2 b27) (neg2 b69) (neg2 b18) b26 (neg2 b3) (neg2 b80) (neg2 b25) b123 (neg2 b225)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b72 : ¬ v 72 := u5x1 (d15697 v h) (neg2 b70) (neg2 b69) b19 b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b224 : ¬ v 224 := u11x0 (d15227 v h) b33 b23 b155 b124 b160 b125 b161 b123 b350 b41
  have b267 : ¬ v 267 := u7x0 (d16134 v h) b23 b155 b350 b348 b154 b157
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b43 : v 43 := u15x0 (d16136 v h) b224 b31 b23 b125 (neg2 b107) b155 b119 b124 b41 b154 b26 (neg2 b25) b33 (neg2 b225)
  have b265 : v 265 := u9x0 (d16137 v h) (neg2 b70) b71 (neg2 b27) (neg2 b69) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b82 : ¬ v 82 := u3x1 h.g30.c3902 (neg2 b222) b33
  have b271 : ¬ v 271 := u3x0 h.g46.c6518 (neg2 b216) b31
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b20 : v 20 := u3x2 h.g45.c6466 (neg2 b265) (neg2 b132)
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b11 : v 11 := u5x2 h.g9.c858 b2 b9 b71 b72
  exact u4x4 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27) (neg2 b30)

theorem d16139 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 265 ∨ v 43 ∨ ¬ v 106 ∨ ¬ v 2 ∨ ¬ v 29 ∨ v 77 ∨ v 41 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b18 : v 18 := u5x0 (d16129 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b120 : v 120 := u15x10 (d15752 v h) b265 (neg2 b220) b121 b224 b160 (neg2 b106) b10 b21 (neg2 b29) b267 (neg2 b27) b41 b33 (neg2 b225)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b79 : ¬ v 79 := u3x1 h.g23.c3246 (neg2 b120) b26
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b20 : v 20 := u5x0 h.g13.c1447 b77 (neg2 b74) b79 b24
  have b115 : v 115 := u6x2 (d15332 v h) (neg2 b88) b33 b223 b41 (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b270 : v 270 := u5x4 (d12747 v h) b276 b274 b7 (neg2 b261)
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  exact u5x5 h.g26.c3556 (neg2 b168) b164 b165 b166 b167

theorem d16141 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 23 ∨ ¬ v 45 ∨ ¬ v 216 ∨ v 277 ∨ v 278 ∨ v 127 ∨ v 199 ∨ ¬ v 29 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b278 : ¬ v 278 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g6.c556 (neg2 b29) (neg2 b31) (neg2 b45)
  have b279 : ¬ v 279 := u3x0 h.g46.c6584 (neg2 b216) b14
  have b235 : v 235 := u5x4 h.g43.c5928 b23 b127 b47 b199
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  exact u3x3 h.g46.c6589 (neg2 b280) (neg2 b235) b6

theorem d16142 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 101 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b50 : v 50 := u3x2 h.g22.c3100 (neg2 b101) (neg2 b89)
  exact u4x4 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d16143 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 43 ∨ v 71 ∨ ¬ v 27 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b18 : v 18 := u5x0 (d16129 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b41 : ¬ v 41 := u11x0 (d16131 v h) b71 (neg2 b27) (neg2 b69) (neg2 b18) b26 (neg2 b3) (neg2 b80) (neg2 b25) b123 (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b70 : ¬ v 70 := u8x0 (d16138 v h) b71 (neg2 b27) (neg2 b69) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b89 : ¬ v 89 := u4x0 (d16142 v h) (neg2 b101) (neg2 b18) (neg2 b17)
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b29 : v 29 := u5x1 h.g14.c1654 b26 b70 b71 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b77 : ¬ v 77 := u5x1 h.g14.c1627 b26 b70 b71 (neg2 b80)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b88 : ¬ v 88 := u13x0 (d16139 v h) b265 b43 (neg2 b106) (neg2 b2) (neg2 b29) b77 b41 (neg2 b27) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b278 : ¬ v 278 := u2x0 h.g46.c6570 b172
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b45 : v 45 := u3x2 h.g52.c7163 (neg2 b349) (neg2 b208)
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b31 : ¬ v 31 := u13x0 (d16141 v h) b23 (neg2 b45) (neg2 b216) b277 b278 b127 b199 (neg2 b29) (neg2 b69) (neg2 b3) (neg2 b25) b6
  have b215 : v 215 := u4x3 h.g30.c3863 (neg2 b216) b213 b214
  exact u3x3 h.g30.c3859 (neg2 b215) (neg2 b80) b31

theorem d16144 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 71 ∨ ¬ v 27 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u5x0 (d16129 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b70 : ¬ v 70 := u8x0 (d16138 v h) b71 (neg2 b27) (neg2 b69) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b89 : ¬ v 89 := u4x0 (d16142 v h) (neg2 b101) (neg2 b18) (neg2 b17)
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b29 : v 29 := u5x1 h.g14.c1654 b26 b70 b71 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b41 : ¬ v 41 := u11x0 (d16131 v h) b71 (neg2 b27) (neg2 b69) (neg2 b18) b26 (neg2 b3) (neg2 b80) (neg2 b25) b123 (neg2 b225)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b127 : v 127 := u9x0 (d16143 v h) b43 b71 (neg2 b27) (neg2 b69) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  exact u4x4 h.g30.c3863 (neg2 b216) b213 b214 b215

theorem d16145 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 45 ∨ v 160 ∨ v 10 ∨ v 21 ∨ v 41 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b161 : v 161 := u8x1 (d15772 v h) b265 b160 b45 b10 b21 b41 (neg2 b225)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  exact u3x3 h.g52.c7163 (neg2 b349) (neg2 b208) b45

theorem d16146 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 27 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b18 : v 18 := u5x0 (d16129 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b41 : ¬ v 41 := u11x0 (d16131 v h) b71 (neg2 b27) (neg2 b69) (neg2 b18) b26 (neg2 b3) (neg2 b80) (neg2 b25) b123 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b70 : ¬ v 70 := u8x0 (d16138 v h) b71 (neg2 b27) (neg2 b69) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b29 : v 29 := u5x1 h.g14.c1654 b26 b70 b71 (neg2 b80)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b43 : v 43 := u8x0 (d16144 v h) b71 (neg2 b27) (neg2 b69) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b265 : v 265 := u7x0 (d16145 v h) b45 b160 b10 b21 b41 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b88 : ¬ v 88 := u5x4 h.g17.c2223 b42 b45 b70 b71
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b349 : ¬ v 349 := u3x0 h.g52.c7163 (neg2 b208) b45
  have b321 : ¬ v 321 := u3x0 h.g50.c6931 (neg2 b208) b45
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d16147 (v : Nat → Prop) (h : Inputs v) : v 155 ∨ v 200 ∨ v 156 ∨ v 120 ∨ ¬ v 71 ∨ v 154 ∨ ¬ v 69 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : ¬ v 155 := fun z => rejected (Or.inl z)
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b70 : ¬ v 70 := u4x2 (d11618 v h) b6 (neg2 b71) b105
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b119 : v 119 := u8x3 (d12277 v h) (neg2 b80) b120 b156 b155 b154 b26 b118
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b78 : ¬ v 78 := u3x1 h.g23.c3238 (neg2 b119) b26
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b269 : ¬ v 269 := u3x0 h.g45.c6498 (neg2 b122) b26
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b271 : v 271 := u5x4 (d10668 v h) b267 b20 b265 b269
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d16148 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u5x0 (d16129 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b71 : v 71 := u7x0 (d16146 v h) (neg2 b27) (neg2 b69) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b70 : ¬ v 70 := u4x2 (d11618 v h) b6 (neg2 b71) b105
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b89 : ¬ v 89 := u4x0 (d16142 v h) (neg2 b101) (neg2 b18) (neg2 b17)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b200 : ¬ v 200 := u2x0 h.g29.c3756 b89
  have b155 : v 155 := u13x0 (d16147 v h) b200 b156 b120 (neg2 b71) b154 (neg2 b69) b26 (neg2 b3) (neg2 b80) (neg2 b25) b118 (neg2 b225)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b78 : ¬ v 78 := u3x1 h.g25.c3470 (neg2 b155) b26
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b29 : v 29 := u5x1 h.g14.c1657 b26 b70 (neg2 b79) (neg2 b80)
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  exact u4x4 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d16149 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 19 ∨ ¬ v 107 ∨ v 155 ∨ v 119 ∨ v 160 ∨ v 196 ∨ v 198 ∨ v 162 ∨ v 154 ∨ v 195 ∨ v 159 ∨ ¬ v 18 ∨ v 157 ∨ v 121 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b267 : ¬ v 267 := u8x0 (d15523 v h) b157 b154 b155 b196 b43 b198 b195
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u3x3 h.g45.c6432 (neg2 b261) (neg2 b127) b6

theorem d16150 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 41 ∨ ¬ v 107 ∨ v 155 ∨ v 160 ∨ v 162 ∨ v 154 ∨ v 159 ∨ v 157 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b265 : v 265 := u8x5 (d16044 v h) b43 b162 b41 (neg2 b107) b159 b160 (neg2 b225)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  exact u2x2 (d12718 v h) b261 b158

theorem d16151 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 19 ∨ ¬ v 107 ∨ v 155 ∨ v 196 ∨ v 198 ∨ v 154 ∨ v 195 ∨ ¬ v 18 ∨ v 157 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  exact u4x4 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d16152 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 126 ∨ ¬ v 69 ∨ v 4 ∨ ¬ v 18 ∨ v 157 ∨ v 121 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : v 19 := u11x9 (d15700 v h) (neg2 b75) b124 b196 b160 b126 b162 b234 b198 (neg2 b69) b6
  have b41 : ¬ v 41 := u17x0 (d16149 v h) (neg2 b19) (neg2 b107) b155 b119 b160 b196 b198 b162 b154 b195 b159 (neg2 b18) b157 b121 b118 (neg2 b225)
  have b43 : v 43 := u10x0 (d16150 v h) b41 (neg2 b107) b155 b160 b162 b154 b159 b157 (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u10x0 (d16151 v h) (neg2 b19) (neg2 b107) b155 b196 b198 b154 b195 (neg2 b18) b157
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b34) (neg2 b35)

theorem d16153 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 106 ∨ v 70 ∨ v 27 ∨ v 154 ∨ v 159 ∨ v 231 ∨ ¬ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b77 : ¬ v 77 := u5x1 h.g14.c1627 b26 b70 b71 (neg2 b80)
  have b29 : v 29 := u5x1 h.g14.c1654 b26 b70 b71 (neg2 b80)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b19 : v 19 := u14x8 (d15366 v h) (neg2 b80) b70 b109 (neg2 b101) b81 (neg2 b79) b26 b27 (neg2 b3) b159 b154 (neg2 b25) (neg2 b225)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b199 : ¬ v 199 := u4x1 (d15761 v h) b5 b10 (neg2 b225)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b41 : ¬ v 41 := u4x2 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b45)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b43 : v 43 := u8x0 (d15839 v h) b127 b235 b162 (neg2 b106) b161 b41 (neg2 b225)
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  exact u3x3 h.g23.c3239 (neg2 b119) (neg2 b86) b42

theorem d16154 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u5x0 (d16129 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b27 : ¬ v 27 := u6x0 (d16148 v h) (neg2 b69) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b70 : ¬ v 70 := u12x0 (d16152 v h) b198 b234 b162 b126 (neg2 b69) b4 (neg2 b18) b157 b121 b81 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b89 : ¬ v 89 := u4x0 (d16142 v h) (neg2 b101) (neg2 b18) (neg2 b17)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b200 : ¬ v 200 := u2x0 h.g29.c3756 b89
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b71 : v 71 := u14x0 (d16153 v h) (neg2 b106) b70 b27 b154 b159 b231 (neg2 b18) b26 (neg2 b3) (neg2 b80) (neg2 b25) b81 (neg2 b225)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b202 : ¬ v 202 := u5x0 (d15111 v h) b110 b109 b28 b20
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b29 : v 29 := u5x1 h.g14.c1657 b26 b70 (neg2 b79) (neg2 b80)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  exact u5x5 (d12977 v h) b267 b271 b269 b265 b27

theorem d16155 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 30 ∨ v 71 ∨ v 127 ∨ ¬ v 27 ∨ v 69 ∨ ¬ v 18 ∨ v 121 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b72 : v 72 := u8x4 (d12365 v h) (neg2 b41) (neg2 b18) (neg2 b30) b71 b69 (neg2 b17) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b105 : v 105 := u9x0 (d15704 v h) (neg2 b72) (neg2 b70) (neg2 b27) (neg2 b41) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b85 : ¬ v 85 := u3x1 h.g22.c3132 (neg2 b105) b43
  have b87 : v 87 := u7x2 (d13268 v h) b42 b46 b85 b71 b69 b101
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b159 : ¬ v 159 := u4x0 (d15685 v h) (neg2 b105) (neg2 b41) (neg2 b17)
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g44.c6235 b24 b127 b163 b199 b235

theorem d16156 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 2 ∨ v 111 ∨ v 110 ∨ v 106 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b20 : v 20 := u3x2 h.g22.c3163 (neg2 b109) (neg2 b73)
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d16157 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 111 ∨ v 41 ∨ v 327 ∨ v 12 ∨ ¬ v 30 ∨ v 71 ∨ v 265 ∨ v 19 ∨ ¬ v 27 ∨ v 110 ∨ v 155 ∨ v 119 ∨ v 69 ∨ ¬ v 18 ∨ v 157 ∨ v 121 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b107 : v 107 := u6x0 (d16156 v h) (neg2 b2) b111 b110 b106 (neg2 b18)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b162 : v 162 := u10x5 (d16150 v h) b43 b41 (neg2 b107) b155 b160 b154 b159 b157 (neg2 b225)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b5 : ¬ v 5 := u8x6 (d12341 v h) (neg2 b30) b72 b71 (neg2 b83) (neg2 b27) (neg2 b35) b69
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b64 : ¬ v 64 := u4x3 h.g2.c181 (neg2 b2) (neg2 b15) (neg2 b58)
  exact u3x3 h.g50.c6991 (neg2 b328) (neg2 b220) b64

theorem d16158 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 46 ∨ v 111 ∨ v 12 ∨ ¬ v 30 ∨ ¬ v 27 ∨ v 110 ∨ v 106 ∨ ¬ v 18 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b2 : ¬ v 2 := u6x1 (d16156 v h) b107 b111 b110 b106 (neg2 b18)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b194 : v 194 := u6x3 (d13966 v h) b46 b273 b12 b11 b2
  exact u3x3 h.g46.c6547 (neg2 b275) (neg2 b194) b2

theorem d16159 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 161 ∨ v 125 ∨ v 41 ∨ v 22 ∨ v 12 ∨ v 265 ∨ v 101 ∨ ¬ v 18 ∨ v 157 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b156 : v 156 := u9x4 (d15783 v h) b261 b157 b265 b22 b154 b322 b320 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b224 : ¬ v 224 := u12x0 (d15217 v h) b115 b319 b22 b12 b33 b124 b160 b125 b161 b123 b41
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b326 : v 326 := u4x1 h.g50.c6992 (neg2 b94) b327 b328
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  exact u2x2 (d8073 v h) (neg2 b326) b57

theorem d16160 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 127 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16154 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b18 : v 18 := u5x0 (d16129 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b41 : ¬ v 41 := u12x0 (d16155 v h) (neg2 b30) b71 b127 (neg2 b27) b69 (neg2 b18) b121 (neg2 b3) (neg2 b25) b81 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b43 : v 43 := u19x0 (d16157 v h) b111 b41 b327 b12 (neg2 b30) b71 b265 b19 (neg2 b27) b110 b155 b119 b69 (neg2 b18) b157 b121 b33 (neg2 b225)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b107 : v 107 := u10x0 (d16158 v h) b46 b111 b12 (neg2 b30) (neg2 b27) b110 b106 (neg2 b18) (neg2 b225)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b261 : v 261 := u12x0 (d16159 v h) b161 b125 b41 b22 b12 b265 b101 (neg2 b18) b157 b33 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b42 : v 42 := u5x0 h.g17.c2187 b69 b46 b71 (neg2 b88)
  have b34 : v 34 := u5x0 h.g15.c1861 b69 b38 b71 b72
  exact u4x4 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42) (neg2 b43)

theorem d16161 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 27 ∨ ¬ v 70 ∨ v 4 ∨ v 26 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 118 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b154 : v 154 := u8x5 (d12277 v h) (neg2 b80) b120 b156 b119 b155 b26 b118
  exact u2x2 h.g25.c3458 (neg2 b154) b85

theorem d16162 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 127 ∨ ¬ v 30 ∨ v 71 ∨ ¬ v 27 ∨ v 69 ∨ ¬ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b72 : v 72 := u8x4 (d12365 v h) (neg2 b41) (neg2 b18) (neg2 b30) b71 b69 (neg2 b17) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b105 : v 105 := u9x0 (d15704 v h) (neg2 b72) (neg2 b70) (neg2 b27) (neg2 b41) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b85 : ¬ v 85 := u3x1 h.g22.c3132 (neg2 b105) b43
  have b87 : v 87 := u7x2 (d13268 v h) b42 b46 b85 b71 b69 b101
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  exact u3x3 h.g24.c3280 (neg2 b125) (neg2 b87) b43

theorem d16163 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 87 ∨ v 111 ∨ ¬ v 127 ∨ v 71 ∨ ¬ v 27 ∨ v 69 ∨ ¬ v 18 ∨ v 26 ∨ v 123 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b2 : ¬ v 2 := u6x1 (d16156 v h) b107 b111 b110 b106 (neg2 b18)
  have b72 : ¬ v 72 := u3x1 h.g24.c3285 (neg2 b126) b6
  exact u7x7 (d12376 v h) b71 b2 b72 b26 (neg2 b27) (neg2 b5) b69

theorem d16164 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u5x0 (d16129 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b69 : ¬ v 69 := u5x0 (d16154 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : ¬ v 71 := u9x0 (d16161 v h) (neg2 b27) (neg2 b70) b4 b26 (neg2 b80) (neg2 b25) b118 b6
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b127 : v 127 := u7x1 (d16160 v h) b71 (neg2 b27) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b41 : ¬ v 41 := u11x0 (d16162 v h) (neg2 b127) (neg2 b30) b71 (neg2 b27) b69 (neg2 b18) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b43 : v 43 := u11x0 (d16163 v h) (neg2 b87) b111 (neg2 b127) b71 (neg2 b27) b69 (neg2 b18) b26 b123 b6
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b42 : ¬ v 42 := u7x2 (d15798 v h) (neg2 b5) (neg2 b43) b12 (neg2 b30) (neg2 b27) (neg2 b225)
  have b212 : ¬ v 212 := u3x1 h.g52.c7164 (neg2 b349) b46
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b194 : ¬ v 194 := u3x1 h.g52.c7160 (neg2 b349) b42
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  exact u5x5 h.g41.c5523 b12 b122 b46 b194 (neg2 b248)

theorem d16165 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 111 ∨ v 27 ∨ v 110 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  exact u2x2 h.g22.c3160 (neg2 b109) b77

theorem d16166 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 247 ∨ v 139 ∨ v 211 ∨ v 46 ∨ v 42 ∨ v 43 ∨ v 22 ∨ v 12 ∨ v 71 ∨ v 69 ∨ v 137 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inl z))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b85 : v 85 := u7x3 (d13268 v h) b42 b46 b87 b71 b69 b101
  have b245 : ¬ v 245 := u3x0 h.g32.c4052 (neg2 b85) b46
  have b209 : ¬ v 209 := u3x0 h.g29.c3820 (neg2 b85) b46
  exact u10x10 (d11808 v h) b22 b139 b211 b247 (neg2 b75) b6 b209 b245 b12 b137

theorem d16167 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 43 ∨ v 27 ∨ v 110 ∨ v 106 ∨ ¬ v 70 ∨ v 4 ∨ v 26 ∨ ¬ v 80 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b85 : ¬ v 85 := u3x1 h.g22.c3132 (neg2 b105) b43
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  exact u7x7 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154

theorem d16168 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 107 ∨ v 43 ∨ v 12 ∨ ¬ v 30 ∨ v 71 ∨ v 69 ∨ ¬ v 18 ∨ ¬ v 25 ∨ v 137 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b72 : v 72 := u8x4 (d12365 v h) (neg2 b41) (neg2 b18) (neg2 b30) b71 b69 (neg2 b17) (neg2 b25)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  exact u13x13 (d16166 v h) (neg2 b107) b247 b139 b211 b46 b42 b43 b22 b12 b71 b69 b137 b6

theorem d16169 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 265 ∨ v 12 ∨ v 71 ∨ v 27 ∨ v 69 ∨ v 4 ∨ ¬ v 18 ∨ v 26 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b107 : v 107 := u10x0 (d16167 v h) b43 b27 b110 b106 (neg2 b70) b4 b26 (neg2 b80) b118
  have b41 : ¬ v 41 := u11x0 (d16168 v h) (neg2 b107) b43 b12 (neg2 b30) b71 b69 (neg2 b18) (neg2 b25) b137 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : v 159 := u8x4 (d16044 v h) b43 b162 b41 (neg2 b107) b265 b160 (neg2 b225)
  exact u2x2 h.g26.c3491 (neg2 b159) b85

theorem d16170 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 218 ∨ v 254 ∨ v 32 ∨ v 24 ∨ v 182 ∨ ¬ v 48 ∨ ¬ v 43 ∨ v 27 ∨ v 110 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b15 : ¬ v 15 := u4x1 h.g1.c130 (neg2 b5) (neg2 b43) (neg2 b48)
  have b181 : ¬ v 181 := u3x0 h.g27.c3635 (neg2 b73) b24
  have b253 : ¬ v 253 := u3x0 h.g33.c4099 (neg2 b73) b24
  have b217 : ¬ v 217 := u3x0 h.g30.c3867 (neg2 b73) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d16171 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 30 ∨ v 71 ∨ v 27 ∨ v 78 ∨ v 69 ∨ ¬ v 18 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 137 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b72 : v 72 := u8x4 (d12365 v h) (neg2 b41) (neg2 b18) (neg2 b30) b71 b69 (neg2 b17) (neg2 b25)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g6.c539 (neg2 b25) (neg2 b41) (neg2 b48)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b107 : v 107 := u11x0 (d16170 v h) b218 b254 b32 b24 b182 (neg2 b48) (neg2 b43) b27 b110 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b73 : ¬ v 73 := u9x0 (d16127 v h) b247 b139 b211 (neg2 b75) b22 b12 b137 b6
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b74 : v 74 := u5x2 h.g14.c1687 b27 b73 b31 (neg2 b80)
  have b77 : ¬ v 77 := u7x1 (d16077 v h) (neg2 b14) (neg2 b74) (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b17)
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  exact u7x7 (d15482 v h) (neg2 b41) b78 b79 (neg2 b8) b77 (neg2 b3) (neg2 b17)

theorem d16172 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 159 ∨ v 154 ∨ v 322 ∨ v 350 ∨ v 348 ∨ v 320 ∨ ¬ v 43 ∨ v 265 ∨ v 22 ∨ v 162 ∨ v 101 ∨ ¬ v 18 ∨ v 229 ∨ v 157 ∨ v 121 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b23 : v 23 := u7x1 (d16134 v h) (neg2 b267) b155 b350 b348 b154 b157
  have b156 : v 156 := u9x4 (d15783 v h) b261 b157 b265 b22 b154 b322 b320 b6
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b13 : v 13 := u7x0 (d11145 v h) b214 b178 b250 b251 b215 b179
  have b194 : ¬ v 194 := u3x1 h.g52.c7160 (neg2 b349) b42
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b2 : ¬ v 2 := u4x0 h.g0.c40 (neg2 b13) (neg2 b18) (neg2 b23)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b5 : v 5 := u3x2 h.g46.c6548 (neg2 b275) (neg2 b199)
  exact u4x4 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43) (neg2 b47)

theorem d16173 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16154 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b27 : ¬ v 27 := u5x0 (d16164 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b18 : v 18 := u5x0 (d16129 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b43 : v 43 := u13x0 (d16169 v h) b265 b12 b71 b27 b69 b4 (neg2 b18) b26 (neg2 b80) (neg2 b25) b81 (neg2 b225)
  have b41 : ¬ v 41 := u13x0 (d16171 v h) (neg2 b43) (neg2 b30) b71 b27 b78 b69 (neg2 b18) (neg2 b3) (neg2 b80) (neg2 b25) b137 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b42 : v 42 := u21x0 (d16172 v h) b159 b154 b322 b350 b348 b320 (neg2 b43) b265 b22 b162 b101 (neg2 b18) b229 b157 b121 (neg2 b3) (neg2 b80) (neg2 b25) b118 (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g5.c428 (neg2 b18) (neg2 b42) (neg2 b43)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b267 : v 267 := u9x1 (d16126 v h) b19 (neg2 b75) b159 b162 b126 b160 b124 b123
  have b261 : v 261 := u12x0 (d16159 v h) b161 b125 b41 b22 b12 b265 b101 (neg2 b18) b157 b33 (neg2 b225)
  exact u2x2 (d12724 v h) (neg2 b267) (neg2 b261)

theorem d16174 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 126 ∨ v 27 ∨ v 110 ∨ v 155 ∨ v 124 ∨ v 106 ∨ ¬ v 18 ∨ v 157 ∨ v 123 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b79 : ¬ v 79 := u3x1 h.g24.c3279 (neg2 b125) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b19 : v 19 := u3x2 h.g23.c3278 (neg2 b125) (neg2 b75)
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d16175 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d16097 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b18 : v 18 := u5x0 (d16129 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b69 : ¬ v 69 := u5x0 (d16154 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b27 : ¬ v 27 := u5x0 (d16164 v h) (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b127 : ¬ v 127 := u11x0 (d16174 v h) b126 b27 b110 b155 b124 b106 (neg2 b18) b157 b123 b6
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b71 : v 71 := u6x1 (d16173 v h) b265 (neg2 b3) (neg2 b25) b33 (neg2 b225)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  exact u3x3 (d12717 v h) (neg2 b163) b261 b6

theorem d16176 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b80 : v 80 := u4x0 (d16064 v h) (neg2 b25) b33 (neg2 b225)
  have b3 : ¬ v 3 := u4x0 (d16175 v h) (neg2 b25) b33 (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b71 : ¬ v 71 := u4x0 (d15654 v h) b33 b3 (neg2 b225)
  have b18 : v 18 := u5x1 (d15971 v h) b3 (neg2 b25) b33 (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b41 : ¬ v 41 := u8x0 (d12365 v h) (neg2 b18) (neg2 b30) b71 b72 b69 (neg2 b17) (neg2 b25)
  have b49 : v 49 := u4x2 (d7991 v h) (neg2 b225) b3 b41
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d16184 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 80 ∨ ¬ v 3 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : ¬ v 25 := u3x0 (d16176 v h) b33 (neg2 b225)
  have b79 : ¬ v 79 := u6x0 (d15479 v h) (neg2 b8) b25 b33 (neg2 b3) (neg2 b225)
  exact u6x6 (d15481 v h) b80 b79 (neg2 b8) b25 (neg2 b3) (neg2 b225)

theorem d16185 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 3 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b25 : ¬ v 25 := u3x0 (d16176 v h) b33 (neg2 b225)
  have b105 : v 105 := u5x3 (d15483 v h) b25 b33 (neg2 b3) (neg2 b225)
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : ¬ v 8 := u5x0 (d16184 v h) b80 (neg2 b3) b33 (neg2 b225)
  have b79 : ¬ v 79 := u7x0 (d15474 v h) (neg2 b70) b8 b25 b33 (neg2 b3) (neg2 b225)
  exact u5x5 h.g11.c1201 b8 b77 (neg2 b70) b79 b80

theorem d16186 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : ¬ v 25 := u3x0 (d16176 v h) b33 (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b105 : v 105 := u5x3 (d15483 v h) b25 b33 (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u2x1 h.g56.c7476 (neg2 b105)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b80 : v 80 := u4x0 (d16185 v h) (neg2 b3) b33 (neg2 b225)
  have b79 : ¬ v 79 := u5x1 (d15468 v h) (neg2 b80) b25 b33 (neg2 b225)
  have b78 : ¬ v 78 := u5x0 (d15475 v h) (neg2 b80) b25 b33 (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d16187 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 18 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d16186 v h) b33 (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b71 : ¬ v 71 := u4x0 (d15654 v h) b33 b3 (neg2 b225)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b199 : ¬ v 199 := u3x1 h.g48.c6813 (neg2 b307) b6
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b42 : v 42 := u7x3 (d15161 v h) b72 b71 b18 b69 (neg2 b41) (neg2 b17)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b43 : ¬ v 43 := u4x3 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b42)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  exact u8x8 (d15730 v h) (neg2 b5) b71 b43 b72 b69 (neg2 b26) (neg2 b27) (neg2 b225)

theorem d16188 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b3 : ¬ v 3 := u3x0 (d16186 v h) b33 (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b25 : ¬ v 25 := u3x0 (d16176 v h) b33 (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g31.c3918 (neg2 b224) (neg2 b84) b33

theorem d16189 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b3 : ¬ v 3 := u3x0 (d16186 v h) b33 (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b25 : ¬ v 25 := u3x0 (d16176 v h) b33 (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g30.c3910 (neg2 b223) (neg2 b83) b33

theorem d16190 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 26 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d16186 v h) b33 (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u4x0 (d15654 v h) b33 b3 (neg2 b225)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b70 : v 70 := u4x1 h.g10.c1029 b69 b71 b72
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b25 : ¬ v 25 := u3x0 (d16176 v h) b33 (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x0 (d16188 v h) b33 (neg2 b225)
  have b80 : ¬ v 80 := u3x0 (d16189 v h) b33 (neg2 b225)
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b199 : ¬ v 199 := u3x1 h.g48.c6813 (neg2 b307) b6
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u6x1 (d16187 v h) b4 (neg2 b27) (neg2 b26) b33 (neg2 b225)
  have b43 : v 43 := u8x2 (d15730 v h) (neg2 b5) b71 b72 b69 (neg2 b26) (neg2 b27) (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  exact u7x7 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b72 b69

theorem d16191 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 20 ∨ ¬ v 44 ∨ ¬ v 42 ∨ v 18 ∨ v 194 ∨ v 199 ∨ v 261 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b230 : v 230 := u5x4 h.g36.c4709 b6 b122 b43 b194
  have b235 : ¬ v 235 := u5x4 h.g36.c4710 b6 b122 b43 b194
  have b34 : v 34 := u5x1 h.g35.c4511 b18 (neg2 b158) b199 (neg2 b230)
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  exact u4x4 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b42) (neg2 b44)

theorem d16192 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 26 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d16186 v h) b33 (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u4x0 (d15654 v h) b33 b3 (neg2 b225)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b70 : v 70 := u4x1 h.g10.c1029 b69 b71 b72
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b25 : ¬ v 25 := u3x0 (d16176 v h) b33 (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x0 (d16188 v h) b33 (neg2 b225)
  have b80 : ¬ v 80 := u3x0 (d16189 v h) b33 (neg2 b225)
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b199 : ¬ v 199 := u3x1 h.g48.c6813 (neg2 b307) b6
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b42 : v 42 := u7x3 (d15161 v h) b72 b71 b18 b69 (neg2 b41) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b20 : ¬ v 20 := u4x1 h.g5.c423 (neg2 b17) (neg2 b41) (neg2 b44)
  have b43 : v 43 := u9x0 (d16191 v h) b20 (neg2 b44) (neg2 b42) b18 b194 b199 b261 b6
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b34 : ¬ v 34 := u8x1 (d12581 v h) b68 (neg2 b26) (neg2 b78) b33 b67 b66 b25
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b58 : v 58 := u5x4 h.g35.c4503 b18 b34 b163 b199
  have b60 : v 60 := u5x4 h.g38.c4910 b7 b36 b153 b189
  exact u4x4 h.g8.c737 (neg2 b42) (neg2 b44) (neg2 b58) (neg2 b60)

theorem d16193 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 20 ∨ ¬ v 18 ∨ v 27 ∨ v 194 ∨ v 199 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 8 ∨ v 124 ∨ ¬ v 10 ∨ v 163 ∨ ¬ v 158 ∨ v 153 ∨ v 347 ∨ v 375 ∨ v 33 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b21 : ¬ v 21 := u4x1 h.g4.c374 (neg2 b18) (neg2 b26) (neg2 b29)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b235 : ¬ v 235 := u5x4 h.g37.c4737 b6 (neg2 b127) b43 b194
  have b37 : v 37 := u5x1 h.g40.c5314 b21 b163 b199 b235
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b2 : v 2 := u7x6 (d10126 v h) b43 b34 b33 (neg2 b127) b6 b153
  have b204 : ¬ v 204 := u9x6 (d10465 v h) b36 b347 b375 b123 b373 b345 (neg2 b127) b124
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b240 : v 240 := u5x4 h.g37.c4817 b27 (neg2 b127) b43 b204
  exact u5x5 h.g38.c4909 b7 b36 b153 b189 (neg2 b240)

theorem d16194 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : ¬ v 25 := u3x0 (d16176 v h) b33 (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d16186 v h) b33 (neg2 b225)
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x0 (d16188 v h) b33 (neg2 b225)
  have b80 : ¬ v 80 := u3x0 (d16189 v h) b33 (neg2 b225)
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u4x0 (d15654 v h) b33 b3 (neg2 b225)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b70 : v 70 := u4x1 h.g10.c1029 b69 b71 b72
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b199 : ¬ v 199 := u3x1 h.g48.c6813 (neg2 b307) b6
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b27 : ¬ v 27 := u4x0 (d16190 v h) (neg2 b26) b33 (neg2 b225)
  have b18 : v 18 := u4x0 (d16192 v h) (neg2 b26) b33 (neg2 b225)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b20 : v 20 := u5x0 h.g13.c1454 b77 b22 b79 b80
  have b43 : v 43 := u19x0 (d16193 v h) (neg2 b20) (neg2 b18) b27 b194 b199 b189 (neg2 b26) (neg2 b29) (neg2 b8) b124 (neg2 b10) b163 (neg2 b158) b153 b347 b375 b33 b6
  have b2 : v 2 := u7x1 (d15736 v h) b71 (neg2 b5) b42 (neg2 b43) b72 b69
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d16195 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : ¬ v 25 := u3x0 (d16176 v h) b33 (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : ¬ v 3 := u3x0 (d16186 v h) b33 (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b79 : ¬ v 79 := u3x0 (d16188 v h) b33 (neg2 b225)
  have b80 : ¬ v 80 := u3x0 (d16189 v h) b33 (neg2 b225)
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b26 : ¬ v 26 := u3x0 (d16194 v h) b33 (neg2 b225)
  exact u3x3 (d12742 v h) b26 b101 (neg2 b78)

theorem d16196 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 43 ∨ v 41 ∨ ¬ v 27 ∨ ¬ v 69 ∨ v 4 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b235 : ¬ v 235 := u5x4 h.g36.c4683 b5 b35 b43 b189
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b70 : ¬ v 70 := u12x0 (d15875 v h) (neg2 b42) b5 b43 b41 b19 (neg2 b27) b4 (neg2 b26) b18 b123 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b161 : v 161 := u8x5 (d15839 v h) b43 b127 b235 b162 (neg2 b106) b41 (neg2 b225)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  exact u3x3 h.g26.c3512 (neg2 b161) (neg2 b83) b35

theorem d16197 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 41 ∨ ¬ v 27 ∨ ¬ v 69 ∨ v 4 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b127 : v 127 := u9x0 (d16196 v h) b43 b41 (neg2 b27) (neg2 b69) b4 (neg2 b26) (neg2 b25) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : ¬ v 158 := u11x2 (d15676 v h) (neg2 b127) (neg2 b69) b43 b19 (neg2 b27) b18 b4 (neg2 b26) b123 b6
  exact u2x2 (d12718 v h) b261 b158

theorem d16198 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 265 ∨ ¬ v 27 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b41 : ¬ v 41 := u7x2 (d15681 v h) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b43 : v 43 := u8x0 (d16197 v h) b41 (neg2 b27) (neg2 b69) b4 (neg2 b26) (neg2 b25) (neg2 b225)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b72 : ¬ v 72 := u5x1 (d15697 v h) (neg2 b70) (neg2 b69) b19 b6
  exact u17x17 (d16071 v h) (neg2 b70) (neg2 b43) b265 b378 b376 b85 b72 b226 b154 b159 b105 (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b118 (neg2 b225)

theorem d16199 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ ¬ v 27 ∨ v 71 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b41 : ¬ v 41 := u7x2 (d15681 v h) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b43 : v 43 := u8x0 (d16197 v h) b41 (neg2 b27) (neg2 b69) b4 (neg2 b26) (neg2 b25) (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b70 : ¬ v 70 := u8x0 (d16198 v h) b265 (neg2 b27) (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b75 : ¬ v 75 := u11x0 (d15700 v h) b124 b196 b160 b126 b162 b234 b198 (neg2 b69) b19 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u16x0 (d15727 v h) b71 b75 b157 b198 b196 (neg2 b74) b73 (neg2 b2) b195 b18 (neg2 b26) (neg2 b27) b154 (neg2 b3) (neg2 b225)
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d16200 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 71 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b41 : ¬ v 41 := u7x2 (d15681 v h) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b43 : v 43 := u8x0 (d16197 v h) b41 (neg2 b27) (neg2 b69) b4 (neg2 b26) (neg2 b25) (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b265 : v 265 := u8x0 (d16199 v h) (neg2 b27) b71 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b230 : ¬ v 230 := u5x4 h.g35.c4439 b2 b34 b42 b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b72 : ¬ v 72 := u5x1 (d15697 v h) (neg2 b70) (neg2 b69) b19 b6
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b220 : ¬ v 220 := u11x5 (d15716 v h) (neg2 b5) b230 b122 b194 (neg2 b43) b71 b72 (neg2 b26) (neg2 b27) (neg2 b225)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b377 : ¬ v 377 := u2x0 h.g55.c7390 b220
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  exact u7x7 (d15213 v h) b88 b156 b155 b160 b161 b18 b85

theorem d16201 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 265 ∨ v 43 ∨ v 27 ∨ ¬ v 69 ∨ v 4 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b41 : v 41 := u11x3 (d15887 v h) (neg2 b70) b265 b43 b27 (neg2 b26) b18 (neg2 b69) (neg2 b25) b118 (neg2 b225)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  exact u18x18 (d15885 v h) b43 b120 b228 b192 b156 b155 b227 b191 b119 (neg2 b107) b160 b42 b190 b226 b154 b159 b118 b6

theorem d16202 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 43 ∨ v 27 ∨ v 80 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b70 : ¬ v 70 := u9x0 (d16201 v h) b265 b43 b27 (neg2 b69) b4 (neg2 b26) (neg2 b25) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b79 : v 79 := u6x0 (d15596 v h) b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  exact u9x9 (d15813 v h) b43 (neg2 b26) b127 (neg2 b69) b27 b41 (neg2 b79) (neg2 b25) (neg2 b225)

theorem d16203 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 261 ∨ ¬ v 5 ∨ v 43 ∨ v 27 ∨ v 71 ∨ v 80 ∨ ¬ v 69 ∨ v 4 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b265 : v 265 := u9x1 (d16201 v h) (neg2 b70) b43 b27 (neg2 b69) b4 (neg2 b26) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b77 : ¬ v 77 := u8x1 (d15945 v h) b76 (neg2 b70) b74 b27 (neg2 b69) (neg2 b25) b6
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  exact u15x15 (d16006 v h) (neg2 b107) b43 b267 b154 (neg2 b22) b77 b261 (neg2 b5) b155 b18 b124 b79 b80 b123 b6

theorem d16204 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 71 ∨ v 80 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u7x0 (d16200 v h) b71 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b127 : v 127 := u9x0 (d16202 v h) b43 b27 b80 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b70 : ¬ v 70 := u12x0 (d16203 v h) b261 (neg2 b5) b43 b27 b71 b80 (neg2 b69) b4 (neg2 b26) (neg2 b25) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b79 : v 79 := u6x0 (d15596 v h) b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  have b21 : v 21 := u5x1 h.g12.c1410 b18 b70 b71 (neg2 b76)
  have b41 : ¬ v 41 := u7x0 (d15714 v h) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b72 : v 72 := u5x4 h.g16.c1897 b34 b37 b70 b71
  have b235 : v 235 := u5x4 h.g35.c4501 b18 b34 b163 b199
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  exact u4x4 (d12728 v h) (neg2 b235) b231 b233 b234

theorem d16205 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 265 ∨ v 71 ∨ v 80 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : v 43 := u8x0 (d16204 v h) b71 b80 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b27 : ¬ v 27 := u7x0 (d16200 v h) b71 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b158 : ¬ v 158 := u11x0 (d15902 v h) b155 b74 (neg2 b70) b265 b27 b154 b18 (neg2 b69) (neg2 b25) (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b5 : v 5 := u12x0 (d15988 v h) b154 (neg2 b8) b265 b27 (neg2 b3) b74 (neg2 b26) (neg2 b70) (neg2 b25) b118 (neg2 b225)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b88 : ¬ v 88 := u7x2 (d15855 v h) (neg2 b122) (neg2 b43) b120 b119 (neg2 b5) b118
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b161 : v 161 := u8x4 (d11105 v h) b88 b155 b265 b156 b160 b159 b154
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b77 : ¬ v 77 := u8x1 (d15945 v h) b76 (neg2 b70) b74 b27 (neg2 b69) (neg2 b25) b6
  have b19 : v 19 := u3x2 h.g26.c3510 (neg2 b161) (neg2 b75)
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  exact u7x7 (d16014 v h) (neg2 b19) (neg2 b43) (neg2 b22) b77 (neg2 b5) b79 b80

theorem d16206 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 71 ∨ v 80 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : ¬ v 27 := u7x0 (d16200 v h) b71 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b70 : ¬ v 70 := u9x0 (d16205 v h) b265 b71 b80 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b57 : ¬ v 57 := u5x1 (d11560 v h) (neg2 b3) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b79 : v 79 := u6x0 (d15596 v h) b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b21 : v 21 := u5x1 h.g12.c1410 b18 b70 b71 (neg2 b76)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b72 : v 72 := u10x1 (d15826 v h) b127 (neg2 b69) b27 (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b31 : ¬ v 31 := u7x0 (d12781 v h) (neg2 b76) (neg2 b101) b105 (neg2 b17) b249 (neg2 b25)
  have b40 : v 40 := u5x4 h.g16.c1899 b34 b37 b70 b71
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b35 : ¬ v 35 := u4x3 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33)
  have b30 : v 30 := u5x2 h.g15.c1760 b27 b29 b31 b32
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b75 : ¬ v 75 := u7x1 (d11784 v h) (neg2 b101) b245 b114 (neg2 b76) (neg2 b30) (neg2 b25)
  exact u5x5 h.g11.c1158 b6 (neg2 b69) b12 b75 b16

theorem d16207 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 71 ∨ v 80 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b127 : v 127 := u8x0 (d16206 v h) b71 b80 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b27 : ¬ v 27 := u7x0 (d16200 v h) b71 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b77 : ¬ v 77 := u8x1 (d15945 v h) b76 (neg2 b70) b74 b27 (neg2 b69) (neg2 b25) b6
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  exact u4x4 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33) (neg2 b38)

theorem d16208 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 80 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u7x0 (d16200 v h) b71 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b127 : v 127 := u8x0 (d16206 v h) b71 b80 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : ¬ v 70 := u8x0 (d16207 v h) b71 b80 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b57 : ¬ v 57 := u5x1 (d11560 v h) (neg2 b3) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b21 : v 21 := u5x1 h.g12.c1410 b18 b70 b71 (neg2 b76)
  have b75 : ¬ v 75 := u6x5 (d12146 v h) b18 b154 (neg2 b158) (neg2 b76) b155
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b31 : ¬ v 31 := u7x0 (d12781 v h) (neg2 b76) (neg2 b101) b105 (neg2 b17) b249 (neg2 b25)
  have b40 : v 40 := u5x4 h.g16.c1899 b34 b37 b70 b71
  have b72 : v 72 := u5x4 h.g16.c1897 b34 b37 b70 b71
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b12 : v 12 := u5x2 h.g10.c1130 b6 b73 b75 (neg2 b72)
  have b30 : v 30 := u5x2 h.g15.c1760 b27 b29 b31 b32
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d16209 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 69 ∨ v 4 ∨ v 18 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b70 : ¬ v 70 := u4x2 (d11618 v h) b6 (neg2 b71) b105
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g36.c4691 b6 b122 b158 b194 b230

theorem d16210 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b71 : ¬ v 71 := u6x0 (d16209 v h) (neg2 b69) b4 b18 (neg2 b25) (neg2 b225)
  have b80 : v 80 := u7x1 (d16208 v h) b71 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b27 : ¬ v 27 := u7x0 (d16200 v h) b71 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b127 : ¬ v 127 := u11x1 (d16081 v h) (neg2 b70) (neg2 b69) b27 b4 b18 (neg2 b3) (neg2 b80) (neg2 b25) b123 (neg2 b225)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b43 : v 43 := u9x2 (d16201 v h) (neg2 b70) b265 b27 (neg2 b69) b4 (neg2 b26) (neg2 b25) (neg2 b225)
  have b158 : ¬ v 158 := u11x0 (d15902 v h) b155 b74 (neg2 b70) b265 b27 b154 b18 (neg2 b69) (neg2 b25) (neg2 b225)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b19 : v 19 := u13x11 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b123
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b35 : ¬ v 35 := u4x3 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b199 : v 199 := u12x0 (d15901 v h) b74 (neg2 b70) b42 b127 b27 b4 b18 (neg2 b69) (neg2 b25) b118 b6
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b230 : v 230 := u5x4 h.g37.c4757 b6 b35 (neg2 b163) (neg2 b199)
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d16211 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b71 : ¬ v 71 := u6x0 (d16209 v h) (neg2 b69) b4 b18 (neg2 b25) (neg2 b225)
  have b27 : ¬ v 27 := u7x0 (d16200 v h) b71 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b80 : v 80 := u7x1 (d16208 v h) b71 (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b70 : ¬ v 70 := u6x0 (d16210 v h) (neg2 b69) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b57 : ¬ v 57 := u5x1 (d11560 v h) (neg2 b3) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b21 : v 21 := u5x1 h.g12.c1410 b18 b70 b71 (neg2 b76)
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b31 : ¬ v 31 := u7x0 (d12781 v h) (neg2 b76) (neg2 b101) b105 (neg2 b17) b249 (neg2 b25)
  have b40 : v 40 := u5x4 h.g16.c1899 b34 b37 b70 b71
  have b84 : ¬ v 84 := u5x4 h.g16.c1898 b34 b37 b70 b71
  have b72 : v 72 := u5x4 h.g16.c1897 b34 b37 b70 b71
  have b30 : v 30 := u5x2 h.g15.c1759 b27 b29 b31 (neg2 b80)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b75 : v 75 := u5x3 h.g11.c1158 b6 (neg2 b69) b12 b16
  exact u10x10 (d11808 v h) b22 b139 b211 b247 (neg2 b75) b6 b209 b245 b12 b137

theorem d16212 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 72 ∨ v 35 ∨ v 19 ∨ ¬ v 27 ∨ v 114 ∨ v 160 ∨ v 196 ∨ v 4 ∨ v 18 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b2 : v 2 := u4x3 (d13114 v h) b4 (neg2 b72) b156
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u7x7 (d12483 v h) (neg2 b84) b35 b197 b161 b160 b196 b5

theorem d16213 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 35 ∨ v 19 ∨ ¬ v 27 ∨ v 82 ∨ v 74 ∨ ¬ v 70 ∨ v 4 ∨ v 34 ∨ v 18 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b107 : ¬ v 107 := u11x0 (d16212 v h) (neg2 b72) b35 b19 (neg2 b27) b114 b160 b196 b4 b18 (neg2 b26)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b75 : ¬ v 75 := u13x0 (d15706 v h) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  exact u5x5 h.g16.c1979 b35 b37 b74 b75 (neg2 b84)

theorem d16214 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b69 : ¬ v 69 := u5x0 (d16211 v h) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b72 : ¬ v 72 := u13x0 (d16213 v h) b35 b19 (neg2 b27) b82 b74 (neg2 b70) b4 b34 b18 (neg2 b26) (neg2 b3) (neg2 b225)
  have b71 : v 71 := u7x1 (d15246 v h) (neg2 b33) b72 b69 (neg2 b26) (neg2 b25) (neg2 b17)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b41 : ¬ v 41 := u7x2 (d15681 v h) (neg2 b27) (neg2 b26) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b10 : v 10 := u5x1 h.g11.c1177 b6 (neg2 b70) (neg2 b71) b76
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u5x5 h.g16.c1981 b35 b37 b74 (neg2 b83) b76

theorem d16215 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 75 ∨ ¬ v 72 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b69 : ¬ v 69 := u5x0 (d16211 v h) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b73 : ¬ v 73 := u3x1 h.g23.c3229 (neg2 b118) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3463 (neg2 b81) b34
  have b226 : ¬ v 226 := u3x0 h.g31.c3927 (neg2 b81) b34
  have b190 : ¬ v 190 := u3x0 h.g28.c3695 (neg2 b81) b34
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d16216 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 71 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16211 v h) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b72 : v 72 := u7x2 (d15246 v h) (neg2 b33) b71 b69 (neg2 b26) (neg2 b25) (neg2 b17)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b27 : ¬ v 27 := u5x0 (d16214 v h) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b118 : ¬ v 118 := u7x0 (d16215 v h) (neg2 b75) (neg2 b72) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b73 : ¬ v 73 := u6x5 (d12310 v h) b18 b157 (neg2 b75) b155 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b32 : v 32 := u5x4 h.g14.c1688 b27 b73 b74 b31
  have b48 : v 48 := u5x4 h.g17.c2215 b42 (neg2 b85) b46 b71
  exact u4x4 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41) (neg2 b48)

theorem d16217 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : ¬ v 27 := u5x0 (d16214 v h) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b69 : ¬ v 69 := u5x0 (d16211 v h) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b72 : v 72 := u7x2 (d15246 v h) (neg2 b33) b71 b69 (neg2 b26) (neg2 b25) (neg2 b17)
  have b75 : ¬ v 75 := u6x0 (d16216 v h) b71 (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b76 : v 76 := u5x4 h.g15.c1734 b27 b29 b74 b75
  have b32 : v 32 := u5x4 h.g15.c1736 b27 b29 b74 b75
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  exact u5x5 h.g16.c1917 b34 b37 b38 b71 b40

theorem d16218 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 118 ∨ v 190 ∨ v 226 ∨ v 154 ∨ v 228 ∨ v 192 ∨ v 156 ∨ v 120 ∨ v 155 ∨ v 227 ∨ v 191 ∨ v 119 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u4x4 h.g34.c4365 b122 b158 b194 b230

theorem d16219 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 39 ∨ ¬ v 75 ∨ v 69 ∨ v 34 ∨ v 18 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  exact u5x5 h.g15.c1867 b34 b69 b38 b39 b72

theorem d16220 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b69 : ¬ v 69 := u5x0 (d16211 v h) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b27 : ¬ v 27 := u5x0 (d16214 v h) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b71 : v 71 := u5x0 (d16217 v h) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b225)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b76 : ¬ v 76 := u14x0 (d16218 v h) b118 b190 b226 b154 b228 b192 b156 b120 b155 b227 b191 b119 b18
  have b10 : v 10 := u5x1 h.g11.c1177 b6 (neg2 b70) (neg2 b71) b76
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b75 : v 75 := u5x3 h.g15.c1734 b27 b29 b74 b76
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  have b249 : ¬ v 249 := u3x0 h.g32.c4074 (neg2 b73) b23
  have b177 : ¬ v 177 := u3x0 h.g27.c3610 (neg2 b73) b23
  have b72 : v 72 := u7x0 (d16219 v h) b39 (neg2 b75) b69 b34 b18 (neg2 b225)
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d16221 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 71 ∨ ¬ v 27 ∨ ¬ v 69 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b72 : ¬ v 72 := u5x1 (d15697 v h) (neg2 b70) (neg2 b69) b19 b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b29 : v 29 := u5x1 h.g14.c1677 b26 b30 b31 b72
  have b37 : v 37 := u5x1 h.g16.c1984 b35 b74 b39 b76
  exact u4x4 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33) (neg2 b37)

theorem d16222 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 27 ∨ ¬ v 69 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : ¬ v 70 := u8x0 (d16221 v h) b71 (neg2 b27) (neg2 b69) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b21 : v 21 := u5x1 h.g12.c1410 b18 b70 b71 (neg2 b76)
  have b75 : ¬ v 75 := u11x0 (d15700 v h) b124 b196 b160 b126 b162 b234 b198 (neg2 b69) b19 b6
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b12 : v 12 := u5x2 h.g10.c1130 b6 b73 b75 (neg2 b72)
  have b32 : v 32 := u5x4 h.g14.c1655 b26 b29 b70 b71
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  exact u7x7 (d11677 v h) b6 b35 b30 b40 b73 (neg2 b25) (neg2 b33)

theorem d16223 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 69 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b71 : v 71 := u7x0 (d16222 v h) (neg2 b27) (neg2 b69) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b70 : ¬ v 70 := u4x2 (d11618 v h) b6 (neg2 b71) b105
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  exact u13x13 (d15347 v h) (neg2 b76) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159

theorem d16224 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 71 ∨ ¬ v 69 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u6x0 (d16223 v h) (neg2 b69) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u6x3 (d15596 v h) b79 b78 (neg2 b17) (neg2 b33) (neg2 b3)
  have b77 : v 77 := u8x0 (d15611 v h) (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b33) (neg2 b3)
  have b81 : v 81 := u10x8 (d16112 v h) (neg2 b70) b27 (neg2 b69) b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b225)
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b4 : v 4 := u9x1 (d15426 v h) b18 (neg2 b80) b101 b118 b111 b26 b27 b154
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b72 : ¬ v 72 := u5x4 h.g11.c1154 b6 (neg2 b69) (neg2 b70) b14
  have b34 : v 34 := u5x0 h.g16.c1894 (neg2 b81) b38 b39 b72
  exact u4x4 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33) (neg2 b34)

theorem d16225 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 69 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : ¬ v 27 := u6x0 (d16223 v h) (neg2 b69) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b70 : ¬ v 70 := u7x0 (d16224 v h) b71 (neg2 b69) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b57 : ¬ v 57 := u5x1 (d11560 v h) (neg2 b3) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b80 : ¬ v 80 := u8x5 (d16104 v h) b71 (neg2 b76) b70 b18 b26 (neg2 b25) (neg2 b17)
  have b21 : v 21 := u5x1 h.g12.c1410 b18 b70 b71 (neg2 b76)
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b41 : ¬ v 41 := u8x3 (d15713 v h) (neg2 b106) b27 b26 (neg2 b3) b80 (neg2 b25) (neg2 b225)
  have b79 : v 79 := u6x0 (d15596 v h) b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b53 : v 53 := u5x3 h.g40.c5239 b10 b37 b158 b230
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b51 : ¬ v 51 := u4x2 h.g5.c463 (neg2 b19) (neg2 b21) (neg2 b53)
  have b35 : ¬ v 35 := u4x3 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33)
  exact u5x5 h.g37.c4751 b6 b35 b158 b51 b230

theorem d16226 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b27 : ¬ v 27 := u6x0 (d16223 v h) (neg2 b69) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b71 : v 71 := u6x0 (d16225 v h) (neg2 b69) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b70 : ¬ v 70 := u4x2 (d11618 v h) b6 (neg2 b71) b105
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b4 : v 4 := u6x2 (d16209 v h) (neg2 b71) (neg2 b69) b18 (neg2 b25) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b57 : ¬ v 57 := u5x1 (d11560 v h) (neg2 b3) b73 (neg2 b25) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b111 : v 111 := u5x1 (d15330 v h) (neg2 b101) b109 b18 b27
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b236 : ¬ v 236 := u2x0 h.g31.c3988 b93
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b165 : ¬ v 165 := u3x0 h.g26.c3535 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b202 : ¬ v 202 := u5x0 (d15111 v h) b110 b109 b28 b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  exact u4x4 h.g38.c4853 b132 b168 b204 b240

theorem d16227 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 75 ∨ v 126 ∨ v 162 ∨ v 234 ∨ v 198 ∨ v 19 ∨ v 160 ∨ v 196 ∨ v 124 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  exact u13x13 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123

theorem d16228 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 71 ∨ v 19 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16226 v h) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b73 : ¬ v 73 := u10x0 (d16227 v h) (neg2 b75) b126 b162 b234 b198 b19 b160 b196 b124
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b32 : v 32 := u5x4 h.g14.c1625 b26 b69 b30 b31
  have b40 : v 40 := u13x2 (d12804 v h) b39 b71 b160 b124 b196 (neg2 b17) (neg2 b75) b30 b6 b73 (neg2 b25) (neg2 b33)
  exact u4x4 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33) (neg2 b40)

theorem d16229 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 27 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b69 : ¬ v 69 := u5x0 (d16226 v h) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b75 : ¬ v 75 := u7x0 (d16228 v h) b71 b19 b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b76 : v 76 := u5x4 h.g16.c1978 b35 b37 b74 b75
  have b40 : v 40 := u5x4 h.g16.c1980 b35 b37 b74 b75
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  exact u5x5 h.g14.c1619 b26 b69 b30 b71 b32

theorem d16230 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16226 v h) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b71 : v 71 := u6x0 (d16229 v h) (neg2 b27) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b10 : v 10 := u5x1 h.g11.c1177 b6 (neg2 b70) (neg2 b71) b76
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b75 : v 75 := u5x3 h.g16.c1978 b35 b37 b74 b76
  have b39 : v 39 := u5x3 h.g16.c1984 b35 b37 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  have b249 : ¬ v 249 := u3x0 h.g32.c4074 (neg2 b73) b23
  have b72 : ¬ v 72 := u10x0 (d11682 v h) b213 b141 b177 b250 b142 b214 b178 b14 b249
  have b30 : v 30 := u5x2 h.g14.c1677 b26 b29 b31 b72
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d16231 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 73 ∨ v 71 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u5x0 (d16230 v h) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16226 v h) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b137 : v 137 := u10x8 (d16128 v h) b71 b27 b69 b18 b26 (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b22 : v 22 := u3x2 h.g24.c3353 (neg2 b137) (neg2 b73)
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d16232 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 71 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16226 v h) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b27 : ¬ v 27 := u5x0 (d16230 v h) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b80 : ¬ v 80 := u7x0 (d16231 v h) (neg2 b73) b71 b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b79 : v 79 := u6x0 (d15596 v h) b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33)
  have b14 : v 14 := u5x3 h.g11.c1181 b6 b10 (neg2 b70) (neg2 b72)
  have b75 : v 75 := u5x3 h.g11.c1175 b6 b10 (neg2 b70) (neg2 b72)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b19 : v 19 := u7x2 (d16228 v h) (neg2 b75) b71 b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b35 : v 35 := u5x0 h.g16.c1984 b37 b74 b39 b76
  exact u4x4 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d16233 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16226 v h) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b76 : v 76 := u6x0 (d16232 v h) b71 b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b80 : ¬ v 80 := u5x4 h.g14.c1618 b26 b69 b30 b71
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  have b79 : v 79 := u6x0 (d15596 v h) b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b73 : v 73 := u8x1 (d12858 v h) b40 (neg2 b70) b101 (neg2 b33) b30 (neg2 b25) (neg2 b3)
  have b34 : v 34 := u5x0 h.g15.c1863 b69 b38 b71 b40
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  exact u14x14 (d16218 v h) (neg2 b76) b118 b190 b226 b154 b228 b192 b156 b120 b155 b227 b191 b119 b18

theorem d16234 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16226 v h) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b27 : ¬ v 27 := u5x0 (d16230 v h) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b71 : v 71 := u5x0 (d16233 v h) b18 (neg2 b3) (neg2 b25) (neg2 b225)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b8 : v 8 := u3x2 h.g22.c3178 (neg2 b111) (neg2 b71)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b80 : v 80 := u8x3 (d15400 v h) (neg2 b105) b36 b20 b78 (neg2 b33) b27 (neg2 b17)
  have b29 : v 29 := u5x1 h.g15.c1738 b27 b74 (neg2 b79) (neg2 b80)
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b22 : ¬ v 22 := u9x0 (d16121 v h) b112 (neg2 b71) b69 b26 (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b76 : v 76 := u5x4 h.g11.c1177 b6 b10 (neg2 b70) (neg2 b71)
  exact u8x8 (d12046 v h) b22 b209 b245 (neg2 b76) b6 b12 (neg2 b71) b137

theorem d16235 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 69 ∨ v 35 ∨ v 19 ∨ v 34 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u11x11 (d12840 v h) b39 b6 (neg2 b84) b35 (neg2 b69) b197 b161 b196 b160 b233 b23

theorem d16236 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 70 ∨ v 71 ∨ v 34 ∨ v 26 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : v 37 := u5x1 h.g16.c1897 b34 b70 b71 b72
  have b29 : v 29 := u5x1 h.g14.c1653 b26 b70 b71 b72
  exact u4x4 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33) (neg2 b37)

theorem d16237 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 135 ∨ v 207 ∨ v 243 ∨ v 171 ∨ v 205 ∨ v 241 ∨ v 169 ∨ v 29 ∨ v 133 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b135 : ¬ v 135 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b172 : ¬ v 172 := u4x0 h.g27.c3581 b169 b170 b171
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d16238 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 133 ∨ v 70 ∨ ¬ v 69 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b72 : v 72 := u7x0 (d16236 v h) b70 b71 b34 b26 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b29 : ¬ v 29 := u4x1 h.g6.c508 (neg2 b25) (neg2 b33) (neg2 b37)
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b171 : ¬ v 171 := u3x0 h.g27.c3575 (neg2 b72) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b80 : ¬ v 80 := u5x4 h.g14.c1654 b26 b29 b70 b71
  have b79 : ¬ v 79 := u10x0 (d16237 v h) b135 b207 b243 b171 b205 b241 b169 b29 b133
  have b20 : v 20 := u6x1 (d15962 v h) (neg2 b101) b26 b105 b79 b80
  have b8 : v 8 := u7x0 (d15955 v h) b26 (neg2 b18) b105 (neg2 b69) b79 b80
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d16239 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 27 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b70 : ¬ v 70 := u7x0 (d16235 v h) (neg2 b69) b35 b19 b34 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b133 : ¬ v 133 := u2x0 h.g24.c3325 b82
  have b72 : v 72 := u7x0 (d16236 v h) b70 b71 b34 b26 (neg2 b25) (neg2 b33)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b37 : ¬ v 37 := u8x0 (d16238 v h) b133 b70 (neg2 b69) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b40 : v 40 := u5x4 h.g16.c1899 b34 b37 b70 b71
  have b84 : ¬ v 84 := u5x4 h.g16.c1898 b34 b37 b70 b71
  have b32 : ¬ v 32 := u4x1 h.g6.c511 (neg2 b25) (neg2 b33) (neg2 b40)
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b29 : v 29 := u5x1 h.g14.c1655 b26 b70 b71 b32
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g40.c5314 b21 b37 b163 b199 b235

theorem d16240 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 69 ∨ v 71 ∨ v 34 ∨ v 26 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  exact u4x4 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33) (neg2 b38)

theorem d16241 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 27 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b69 : ¬ v 69 := u6x0 (d16239 v h) (neg2 b27) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b72 : v 72 := u7x0 (d16240 v h) b69 b71 b34 b26 (neg2 b25) (neg2 b33)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b38 : v 38 := u5x2 h.g16.c1996 b35 b37 b75 b76
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b80 : ¬ v 80 := u5x4 h.g14.c1618 b26 b69 b30 b71
  have b79 : v 79 := u6x0 (d15596 v h) b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d16242 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 27 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b76 : v 76 := u6x0 (d16241 v h) (neg2 b27) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b69 : ¬ v 69 := u6x0 (d16239 v h) (neg2 b27) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b72 : v 72 := u7x0 (d16240 v h) b69 b71 b34 b26 (neg2 b25) (neg2 b33)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b73 : ¬ v 73 := u10x0 (d16227 v h) (neg2 b75) b126 b162 b234 b198 b19 b160 b196 b124
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b57 : ¬ v 57 := u5x1 (d11560 v h) (neg2 b3) b73 (neg2 b25) (neg2 b33)
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b77 : v 77 := u8x0 (d11437 v h) (neg2 b84) b23 (neg2 b17) b78 b39 (neg2 b76) (neg2 b33)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b137 : ¬ v 137 := u3x0 h.g24.c3354 (neg2 b77) b30
  have b209 : ¬ v 209 := u3x0 h.g29.c3818 (neg2 b77) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  exact u10x10 (d11808 v h) b22 b139 b211 b247 (neg2 b75) b6 b209 b245 b12 b137

theorem d16243 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 27 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b69 : ¬ v 69 := u6x0 (d16239 v h) (neg2 b27) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b72 : v 72 := u7x0 (d16240 v h) b69 b71 b34 b26 (neg2 b25) (neg2 b33)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : ¬ v 107 := u6x0 (d16242 v h) (neg2 b27) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b76 : v 76 := u6x0 (d16241 v h) (neg2 b27) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u6x3 (d15596 v h) b79 b78 (neg2 b17) (neg2 b33) (neg2 b3)
  have b20 : v 20 := u5x0 h.g13.c1464 (neg2 b73) b78 b79 (neg2 b76)
  have b2 : ¬ v 2 := u6x1 (d16156 v h) b107 b111 b110 b106 (neg2 b18)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b83 : ¬ v 83 := u13x0 (d15430 v h) b36 b34 b190 b226 b8 b227 b191 b155 b193 b229 b157 b154
  have b84 : ¬ v 84 := u5x4 h.g17.c2078 b36 b37 b38 b79
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d16244 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b69 : ¬ v 69 := u6x0 (d16239 v h) (neg2 b27) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b72 : v 72 := u7x0 (d16240 v h) b69 b71 b34 b26 (neg2 b25) (neg2 b33)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b107 : ¬ v 107 := u6x0 (d16242 v h) (neg2 b27) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b79 : v 79 := u6x0 (d16243 v h) (neg2 b27) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d16245 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 69 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b27 : ¬ v 27 := u5x0 (d16244 v h) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b80 : v 80 := u6x3 (d15596 v h) b79 b78 (neg2 b17) (neg2 b33) (neg2 b3)
  have b77 : v 77 := u8x0 (d15611 v h) (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b33) (neg2 b3)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b81 : v 81 := u12x10 (d16152 v h) (neg2 b70) b198 b234 b162 b126 (neg2 b69) b4 (neg2 b18) b157 b121 (neg2 b225)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b173 : ¬ v 173 := u3x0 h.g27.c3584 (neg2 b69) b12
  have b137 : ¬ v 137 := u3x0 h.g24.c3352 (neg2 b69) b12
  have b84 : ¬ v 84 := u5x4 h.g16.c1889 b34 (neg2 b81) b38 b71
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b72 : v 72 := u5x4 h.g15.c1888 b34 (neg2 b81) b38 b71
  have b76 : ¬ v 76 := u8x7 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  exact u9x9 (d16127 v h) (neg2 b73) b247 b139 b211 (neg2 b75) b22 b12 b137 b6

theorem d16246 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : ¬ v 27 := u5x0 (d16244 v h) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b70 : ¬ v 70 := u6x0 (d16245 v h) (neg2 b69) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b72 : v 72 := u7x0 (d16236 v h) b70 b71 b34 b26 (neg2 b25) (neg2 b33)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b80 : ¬ v 80 := u14x10 (d16153 v h) b71 (neg2 b106) b70 b27 b154 b159 b231 (neg2 b18) b26 (neg2 b3) (neg2 b25) b81 (neg2 b225)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b41 : ¬ v 41 := u8x3 (d15713 v h) (neg2 b106) b27 b26 (neg2 b3) b80 (neg2 b25) (neg2 b225)
  have b79 : v 79 := u6x0 (d15596 v h) b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b127 : v 127 := u12x0 (d15841 v h) b26 (neg2 b72) (neg2 b69) b27 b41 (neg2 b3) (neg2 b79) b80 (neg2 b25) b118 (neg2 b225)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d16247 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b69 : ¬ v 69 := u5x0 (d16246 v h) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b72 : v 72 := u7x0 (d16240 v h) b69 b71 b34 b26 (neg2 b25) (neg2 b33)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b27 : ¬ v 27 := u5x0 (d16244 v h) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b80 : v 80 := u6x3 (d15596 v h) b79 b78 (neg2 b17) (neg2 b33) (neg2 b3)
  have b77 : v 77 := u8x0 (d15611 v h) (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b33) (neg2 b3)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b159 : ¬ v 159 := u3x0 h.g26.c3495 (neg2 b77) b27
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b19 : v 19 := u13x11 (d15706 v h) (neg2 b75) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b123
  have b84 : ¬ v 84 := u5x4 h.g15.c1862 b34 b69 b38 b71
  have b35 : ¬ v 35 := u4x3 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d16248 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b27 : ¬ v 27 := u5x0 (d16244 v h) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b69 : ¬ v 69 := u5x0 (d16246 v h) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b72 : v 72 := u7x0 (d16240 v h) b69 b71 b34 b26 (neg2 b25) (neg2 b33)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u5x0 (d16247 v h) b71 (neg2 b3) (neg2 b25) (neg2 b225)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b2 : v 2 := u4x3 (d13114 v h) b4 (neg2 b72) b156
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b127 : ¬ v 127 := u11x0 (d16174 v h) b126 b27 b110 b155 b124 b106 (neg2 b18) b157 b123 b6
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d16249 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u4x0 (d16248 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b70 : ¬ v 70 := u7x0 (d16235 v h) (neg2 b69) b35 b19 b34 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33)
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b170 : ¬ v 170 := u3x0 h.g26.c3567 (neg2 b71) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b83 : ¬ v 83 := u5x3 h.g16.c1900 b34 b37 b70 b72
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b5 : v 5 := u7x6 (d12483 v h) (neg2 b84) b35 b197 b161 b160 b196
  have b136 : v 136 := u9x7 (d10768 v h) (neg2 b84) b206 b170 b242 b241 b205 b169 b37
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  exact u2x2 (d8050 v h) (neg2 b136) b9

theorem d16250 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 109 ∨ v 119 ∨ ¬ v 74 ∨ v 105 ∨ ¬ v 69 ∨ v 112 ∨ v 156 ∨ v 120 ∨ ¬ v 18 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b80 : ¬ v 80 := u8x0 (d12277 v h) b120 b156 b119 b155 b154 b26 b118
  exact u7x7 (d15955 v h) b8 b26 (neg2 b18) b105 (neg2 b69) b79 b80

theorem d16251 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b71 : v 71 := u4x0 (d16248 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b70 : ¬ v 70 := u7x0 (d16235 v h) (neg2 b69) b35 b19 b34 (neg2 b3) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b79 : v 79 := u13x0 (d16250 v h) b109 b119 (neg2 b74) b105 (neg2 b69) b112 b156 b120 (neg2 b18) b26 (neg2 b3) (neg2 b17)
  have b29 : ¬ v 29 := u7x0 (d16249 v h) b72 (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b25) (neg2 b225)
  exact u5x5 h.g14.c1656 b26 b29 b70 (neg2 b79) b72

theorem d16252 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u4x0 (d16248 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b72 : v 72 := u6x0 (d16251 v h) (neg2 b69) (neg2 b27) (neg2 b3) (neg2 b25) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b235 : v 235 := u12x1 (d11734 v h) (neg2 b69) b197 b161 b125 b198 b126 b162 b160 b124 b196 b6
  exact u4x4 (d12728 v h) (neg2 b235) b231 b233 b234

theorem d16253 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 37 ∨ v 76 ∨ v 81 ∨ ¬ v 5 ∨ v 82 ∨ ¬ v 27 ∨ ¬ v 71 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b83 : ¬ v 83 := u5x3 h.g16.c1999 b35 b37 b38 b76
  have b84 : ¬ v 84 := u6x4 (d11494 v h) b11 b210 b174 b246 b38
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d16254 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b71 : v 71 := u4x0 (d16248 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b69 : ¬ v 69 := u5x0 (d16252 v h) (neg2 b27) (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b80 : ¬ v 80 := u8x0 (d12277 v h) b120 b156 b119 b155 b154 b26 b118
  have b10 : v 10 := u5x1 h.g11.c1177 b6 (neg2 b70) (neg2 b71) b76
  have b79 : v 79 := u6x0 (d15596 v h) b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b30 : ¬ v 30 := u11x0 (d16253 v h) b37 b76 b81 (neg2 b5) b82 (neg2 b27) (neg2 b71) (neg2 b3) (neg2 b25) (neg2 b33)
  have b32 : v 32 := u5x4 h.g14.c1622 b26 b69 b30 (neg2 b79)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b217 : ¬ v 217 := u3x0 h.g30.c3867 (neg2 b73) b24
  have b253 : ¬ v 253 := u3x0 h.g33.c4099 (neg2 b73) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  exact u9x9 (d11790 v h) (neg2 b71) b148 b182 b254 b218 b217 b181 b16 b253

theorem d16255 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : ¬ v 27 := u4x0 (d16254 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u4x0 (d16248 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b70 : ¬ v 70 := u4x2 (d11618 v h) b6 (neg2 b71) b105
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b83 : ¬ v 83 := u3x1 h.g22.c3180 (neg2 b111) b36
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33)
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b170 : ¬ v 170 := u3x0 h.g26.c3567 (neg2 b71) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b39 : v 39 := u5x3 h.g16.c1903 b34 b37 b70 b72
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b12 : v 12 := u5x2 h.g11.c1159 b6 (neg2 b69) (neg2 b71) b76
  have b80 : v 80 := u5x4 h.g13.c1505 b20 b21 (neg2 b74) b23
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b19 : v 19 := u14x8 (d15366 v h) (neg2 b80) b70 b109 (neg2 b101) b81 (neg2 b79) b26 b27 (neg2 b3) b159 b154 (neg2 b25) (neg2 b225)
  have b35 : v 35 := u5x0 h.g16.c1996 b37 b38 b75 b76
  exact u4x4 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d16256 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b71 : v 71 := u4x0 (d16248 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b70 : ¬ v 70 := u4x2 (d11618 v h) b6 (neg2 b71) b105
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b72 : v 72 := u5x0 (d16255 v h) (neg2 b69) (neg2 b3) (neg2 b25) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b35 : ¬ v 35 := u4x3 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  exact u3x3 (d8738 v h) b35 b5 (neg2 b19)

theorem d16257 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16220 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b18 : v 18 := u4x0 (d16234 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b71 : v 71 := u4x0 (d16248 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b27 : ¬ v 27 := u4x0 (d16254 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b69 : ¬ v 69 := u4x0 (d16256 v h) (neg2 b3) (neg2 b25) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b8 : v 8 := u3x2 h.g22.c3178 (neg2 b111) (neg2 b71)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b80 : v 80 := u8x3 (d15400 v h) (neg2 b105) b36 b20 b78 (neg2 b33) b27 (neg2 b17)
  have b83 : ¬ v 83 := u3x1 h.g22.c3180 (neg2 b111) b36
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b22 : ¬ v 22 := u9x0 (d16121 v h) b112 (neg2 b71) b69 b26 (neg2 b3) (neg2 b80) (neg2 b25) (neg2 b17)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b176 : ¬ v 176 := u5x2 h.g42.c5648 b22 b38 b199 b235
  have b163 : v 163 := u5x2 h.g42.c5639 b22 b38 b199 b235
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b140 : v 140 := u8x2 (d11296 v h) (neg2 b84) b176 b210 b246 b245 b209 b38
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  exact u3x3 h.g45.c6435 (neg2 b261) (neg2 b140) b12

theorem d16258 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 71 ∨ v 35 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d16257 v h) (neg2 b25) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b72 : v 72 := u7x2 (d15246 v h) (neg2 b33) b71 b69 (neg2 b26) (neg2 b25) (neg2 b17)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b199 : v 199 := u5x3 h.g35.c4512 b18 b34 (neg2 b158) b58
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d16259 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 26 ∨ v 71 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u3x0 (d16257 v h) (neg2 b25) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u6x0 (d15871 v h) b71 b72 b3 (neg2 b25) (neg2 b225)
  have b34 : v 34 := u7x3 (d16240 v h) b72 b69 b71 b26 (neg2 b25) (neg2 b33)
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d16260 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d16257 v h) (neg2 b25) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b73 : v 73 := u4x1 (d11564 v h) (neg2 b57) (neg2 b33) (neg2 b25)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b125 : ¬ v 125 := u3x0 h.g24.c3282 (neg2 b95) b59
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d16261 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b72 : ¬ v 72 := u4x0 (d16260 v h) (neg2 b27) (neg2 b25) (neg2 b225)
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b26 : ¬ v 26 := u5x0 (d16258 v h) b71 b35 (neg2 b25) (neg2 b225)
  exact u5x5 (d16259 v h) b72 b26 b71 (neg2 b25) (neg2 b225)

theorem d16262 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d16257 v h) (neg2 b25) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b71 : v 71 := u4x0 (d16261 v h) (neg2 b27) (neg2 b25) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 (d15865 v h) (neg2 b105) (neg2 b17)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b127 : v 127 := u4x0 h.g36.c4609 b163 b199 b235
  have b126 : ¬ v 126 := u3x0 h.g24.c3290 (neg2 b96) b59
  exact u5x5 h.g24.c3291 (neg2 b127) b123 b124 b125 b126

theorem d16263 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 71 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d16257 v h) (neg2 b25) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b72 : v 72 := u7x2 (d15246 v h) (neg2 b33) b71 b69 (neg2 b26) (neg2 b25) (neg2 b17)
  have b35 : v 35 := u5x2 (d16258 v h) (neg2 b26) b71 (neg2 b25) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b73 : v 73 := u4x1 (d11564 v h) (neg2 b57) (neg2 b33) (neg2 b25)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b199 : v 199 := u5x3 h.g35.c4512 b18 b34 (neg2 b158) b58
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d16264 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b27 : ¬ v 27 := u3x0 (d16262 v h) (neg2 b25) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d16257 v h) (neg2 b25) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d16263 v h) b71 (neg2 b25) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b72 : v 72 := u5x0 (d16259 v h) b26 b71 (neg2 b25) (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b111 : ¬ v 111 := u4x1 (d15179 v h) (neg2 b72) b3 (neg2 b225)
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b59 : v 59 := u3x2 h.g22.c3150 (neg2 b107) (neg2 b95)
  exact u4x4 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57) (neg2 b59)

theorem d16265 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b3 : ¬ v 3 := u3x0 (d16257 v h) (neg2 b25) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b71 : v 71 := u3x0 (d16264 v h) (neg2 b25) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b199 : v 199 := u5x3 h.g35.c4512 b18 b34 (neg2 b158) b58
  have b50 : v 50 := u5x3 h.g35.c4509 b18 b34 b163 b58
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  exact u3x3 h.g23.c3223 (neg2 b116) (neg2 b92) b49

theorem d16266 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d16257 v h) (neg2 b25) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b27 : ¬ v 27 := u3x0 (d16262 v h) (neg2 b25) (neg2 b225)
  have b71 : v 71 := u3x0 (d16264 v h) (neg2 b25) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b26 : ¬ v 26 := u3x0 (d16265 v h) (neg2 b25) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b79 : v 79 := u6x2 (d15635 v h) (neg2 b71) b78 (neg2 b25) b3 (neg2 b225)
  have b20 : ¬ v 20 := u6x3 (d15206 v h) (neg2 b71) b77 b78 b3 (neg2 b225)
  have b23 : ¬ v 23 := u8x0 (d14845 v h) (neg2 b57) (neg2 b33) (neg2 b96) (neg2 b84) b78 b77 (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b80 : v 80 := u5x4 h.g13.c1469 b20 (neg2 b73) b78 b23
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b199 : v 199 := u5x3 h.g42.c5641 b22 b38 b163 b62
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d16267 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 57 ∨ v 39 ∨ v 23 ∨ v 114 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b80 : ¬ v 80 := u5x2 (d14899 v h) (neg2 b79) b57 b25 (neg2 b225)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b78 : ¬ v 78 := u3x1 h.g30.c3901 (neg2 b222) b25
  have b20 : v 20 := u5x0 h.g13.c1442 b77 b78 b23 b80
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d16268 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ ¬ v 70 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  exact u6x6 (d15481 v h) b80 b79 (neg2 b8) b25 (neg2 b3) (neg2 b225)

theorem d16269 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 39 ∨ v 23 ∨ v 114 ∨ ¬ v 70 ∨ ¬ v 69 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : ¬ v 79 := u6x0 (d16267 v h) b57 b39 b23 b114 (neg2 b225)
  have b78 : v 78 := u8x4 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b79 (neg2 b33) (neg2 b3)
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b80 : v 80 := u6x0 (d16268 v h) b79 (neg2 b70) (neg2 b69) (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  exact u2x2 h.g30.c3905 (neg2 b223) b95

theorem d16270 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 63 ∨ v 59 ∨ ¬ v 57 ∨ v 76 ∨ v 34 ∨ v 101 ∨ v 72 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b73 : v 73 := u6x2 (d14817 v h) b76 (neg2 b57) (neg2 b3) b74 (neg2 b33)
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b61 : v 61 := u5x1 h.g21.c2959 b59 b74 b63 b76
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b37 : ¬ v 37 := u4x1 h.g8.c676 (neg2 b33) (neg2 b57) (neg2 b61)
  exact u5x5 h.g16.c1915 b34 b37 b38 b71 b72

theorem d16271 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 70 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b57 : v 57 := u8x0 (d16269 v h) b39 b23 b114 (neg2 b70) (neg2 b69) (neg2 b3) (neg2 b225)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b18 : v 18 := u11x0 (d16270 v h) b63 b59 (neg2 b57) b76 b34 b101 b72 b71 (neg2 b3) (neg2 b225)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b222 : ¬ v 222 := u2x0 h.g30.c3897 b94
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b126 : ¬ v 126 := u3x0 h.g24.c3290 (neg2 b96) b59
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g43.c5912 b23 b127 b163 b199 b63

theorem d16272 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 18 ∨ ¬ v 70 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b35 : ¬ v 35 := u9x0 (d16271 v h) (neg2 b70) b72 (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b19 : v 19 := u7x3 (d16235 v h) (neg2 b70) (neg2 b69) b35 b34 (neg2 b3) (neg2 b225)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b79 : v 79 := u6x1 (d16268 v h) b80 (neg2 b70) (neg2 b69) (neg2 b3) (neg2 b225)
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  exact u5x5 h.g13.c1430 b18 b21 b22 (neg2 b75) b72

theorem d16273 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 205 ∨ v 241 ∨ v 169 ∨ v 133 ∨ v 242 ∨ v 206 ∨ v 170 ∨ v 29 ∨ v 39 ∨ v 23 ∨ ¬ v 73 ∨ v 83 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b135 : ¬ v 135 := u2x0 h.g24.c3341 b84
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b80 : ¬ v 80 := u9x4 (d12976 v h) b29 b241 b205 b169 b170 b242 b206 b136
  have b20 : v 20 := u5x0 h.g13.c1469 (neg2 b73) b78 b23 b80
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d16274 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 70 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b35 : ¬ v 35 := u9x0 (d16271 v h) (neg2 b70) b72 (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b34 : v 34 := u10x0 (d16272 v h) b18 (neg2 b70) b72 (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b76 : ¬ v 76 := u14x0 (d16218 v h) b118 b190 b226 b154 b228 b192 b156 b120 b155 b227 b191 b119 b18
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b73 : v 73 := u7x6 (d14814 v h) b76 b6 b35 (neg2 b3) b74 (neg2 b33)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b22 : v 22 := u5x2 h.g12.c1400 b18 (neg2 b73) b71 b72
  have b37 : v 37 := u5x1 h.g16.c1984 b35 b74 b39 b76
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b84 : v 84 := u14x0 (d16273 v h) b205 b241 b169 b133 b242 b206 b170 b29 b39 b23 (neg2 b73) b83 (neg2 b225)
  have b36 : v 36 := u5x0 h.g17.c2030 b77 b38 b39 (neg2 b84)
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b33) (neg2 b36)
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b33) (neg2 b36)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b136 : v 136 := u9x8 (d12976 v h) b29 b241 b205 b169 (neg2 b80) b170 b242 b206
  have b135 : ¬ v 135 := u3x0 h.g24.c3345 (neg2 b80) b29
  exact u4x4 h.g24.c3349 (neg2 b136) b133 b134 b135

theorem d16275 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b35 : ¬ v 35 := u9x0 (d16271 v h) (neg2 b70) b72 (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b18 : v 18 := u9x0 (d16274 v h) (neg2 b70) b72 (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  exact u7x7 (d16235 v h) (neg2 b70) (neg2 b69) b35 b19 b34 (neg2 b3) (neg2 b225)

theorem d16276 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b70 : ¬ v 70 := u8x0 (d16275 v h) b72 (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b2 : v 2 := u4x2 (d7844 v h) b70 b71 b72
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b21 : v 21 := u5x1 h.g12.c1409 b18 b70 b71 b72
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b199 : ¬ v 199 := u4x1 (d15761 v h) b5 b10 (neg2 b225)
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b34 : v 34 := u5x0 h.g16.c1897 b37 b70 b71 b72
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b235 : ¬ v 235 := u5x4 h.g36.c4674 b5 b35 (neg2 b163) b189
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b230 : v 230 := u5x4 h.g40.c5236 b10 b37 b158 (neg2 b208)
  have b61 : v 61 := u5x4 h.g40.c5238 b10 b37 b158 (neg2 b208)
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b280 : ¬ v 280 := u3x0 h.g46.c6588 (neg2 b230) b4
  have b29 : ¬ v 29 := u4x1 h.g7.c603 (neg2 b27) (neg2 b59) (neg2 b61)
  have b41 : ¬ v 41 := u4x2 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b42)
  have b279 : v 279 := u5x3 h.g46.c6594 (neg2 b69) b277 b278 b280
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b204 : v 204 := u4x0 (d8039 v h) b25 (neg2 b225) b41
  have b20 : v 20 := u5x1 (d10668 v h) b267 b265 b269 b271
  have b8 : v 8 := u3x2 h.g46.c6582 (neg2 b279) (neg2 b204)
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d16277 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 208 ∨ v 267 ∨ ¬ v 18 ∨ v 265 ∨ ¬ v 26 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u2x0 (d16266 v h) (neg2 b225)
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b343 : ¬ v 343 := u3x0 h.g52.c7113 (neg2 b208) b29
  have b371 : ¬ v 371 := u3x0 h.g54.c7345 (neg2 b208) b29
  have b315 : ¬ v 315 := u3x0 h.g49.c6881 (neg2 b208) b29
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b20 : v 20 := u5x1 (d10668 v h) b267 b265 b269 b271
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  exact u10x10 (d9178 v h) b28 b371 b343 b315 b344 b372 b316 b36 (neg2 b168) b25

theorem d16278 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b33 : v 33 := u2x0 (d16195 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b70 : ¬ v 70 := u8x0 (d16275 v h) b72 (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b2 : v 2 := u4x2 (d7844 v h) b70 b71 b72
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : v 18 := u8x0 (d16276 v h) b72 (neg2 b69) (neg2 b27) (neg2 b26) b71 (neg2 b3) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b37 : v 37 := u5x1 h.g16.c1897 b34 b70 b71 b72
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b29 : v 29 := u7x0 (d16277 v h) (neg2 b208) b267 (neg2 b18) b265 (neg2 b26) (neg2 b225)
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b58 : ¬ v 58 := u4x2 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  exact u5x5 h.g20.c2872 b58 b61 b70 b71 b72

end Cached8101.EightSquare
