import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup23

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d15199 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u5x0 (d15187 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b26 : ¬ v 26 := u6x0 (d15190 v h) b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u6x0 (d15198 v h) b80 (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b79 : v 79 := u5x3 h.g18.c2330 b44 b77 b78 b80
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b72 : ¬ v 72 := u4x0 (d15179 v h) (neg2 b111) b3 (neg2 b225)
  have b71 : v 71 := u8x4 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b69 (neg2 b41) (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  exact u8x8 (d14844 v h) (neg2 b20) (neg2 b57) (neg2 b33) (neg2 b96) b80 b78 b77 (neg2 b17)

theorem d15200 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u5x0 (d15199 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u6x1 (d15115 v h) (neg2 b26) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u8x1 (d15178 v h) (neg2 b26) b27 (neg2 b80) b3 (neg2 b41) (neg2 b25) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b77 : ¬ v 77 := u10x0 (d15181 v h) (neg2 b26) b27 (neg2 b80) b3 (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b20 : v 20 := u5x0 (d15187 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  have b33 : v 33 := u4x1 (d15193 v h) (neg2 b72) b3 (neg2 b225)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b78 : v 78 := u7x0 (d14921 v h) b79 (neg2 b95) b111 b77 (neg2 b5) (neg2 b6)
  have b204 : v 204 := u10x4 (d12972 v h) (neg2 b78) b28 b167 b239 b166 b238 b236 b164 b132
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d15201 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b80 : v 80 := u5x0 (d15199 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u5x0 (d15187 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u6x1 (d15115 v h) (neg2 b26) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u8x1 (d15178 v h) (neg2 b26) b27 (neg2 b80) b3 (neg2 b41) (neg2 b25) (neg2 b225)
  have b77 : ¬ v 77 := u10x0 (d15181 v h) (neg2 b26) b27 (neg2 b80) b3 (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b72 : ¬ v 72 := u6x0 (d15200 v h) (neg2 b26) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b38 : v 38 := u5x2 h.g17.c2024 b36 b77 b79 (neg2 b84)
  have b62 : v 62 := u5x2 h.g21.c2999 b60 b77 b79 (neg2 b96)
  exact u4x4 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57) (neg2 b62)

theorem d15202 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 77 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : v 80 := u5x0 (d15199 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b27 : ¬ v 27 := u7x1 (d15174 v h) (neg2 b79) (neg2 b80) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  exact u8x8 (d15176 v h) (neg2 b77) (neg2 b79) b27 (neg2 b80) b3 (neg2 b25) (neg2 b5) (neg2 b17)

theorem d15203 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 27 ∨ ¬ v 77 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b26 : ¬ v 26 := u5x0 (d15201 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u5x0 (d15199 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b72 : v 72 := u8x1 (d15197 v h) b71 (neg2 b77) b26 b69 (neg2 b41) (neg2 b25) (neg2 b17)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b33 : v 33 := u4x1 (d15193 v h) (neg2 b72) b3 (neg2 b225)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b210 : ¬ v 210 := u3x0 h.g29.c3827 (neg2 b83) b38
  have b246 : ¬ v 246 := u3x0 h.g32.c4059 (neg2 b83) b38
  have b174 : ¬ v 174 := u3x0 h.g27.c3595 (neg2 b83) b38
  exact u6x6 (d13553 v h) b12 b174 b246 b210 (neg2 b72) b11

theorem d15204 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 79 ∨ v 78 ∨ ¬ v 20 ∨ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b37 : v 37 := u5x1 h.g17.c2060 b36 b78 b79 (neg2 b84)
  have b61 : v 61 := u5x1 h.g21.c3035 b60 b78 b79 (neg2 b96)
  exact u4x4 h.g8.c676 (neg2 b33) (neg2 b37) (neg2 b57) (neg2 b61)

theorem d15205 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u5x0 (d15201 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b80 : v 80 := u5x0 (d15199 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u5x0 (d15187 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : ¬ v 79 := u6x0 (d15202 v h) (neg2 b77) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b71 : ¬ v 71 := u6x0 (d15204 v h) b79 b78 (neg2 b20) b3 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b72 : v 72 := u8x1 (d15197 v h) b71 (neg2 b77) b26 b69 (neg2 b41) (neg2 b25) (neg2 b17)
  have b27 : ¬ v 27 := u7x1 (d15203 v h) b71 (neg2 b77) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b33 : v 33 := u4x1 (d15193 v h) (neg2 b72) b3 (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b18 : v 18 := u12x0 (d15184 v h) (neg2 b30) b71 b105 b46 b26 b3 (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b40 : v 40 := u5x4 h.g15.c1863 b34 b69 b38 b71
  exact u4x4 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41) (neg2 b48)

theorem d15206 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 77 ∨ v 78 ∨ ¬ v 20 ∨ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b39 : v 39 := u5x3 h.g16.c2012 b36 b77 b78 (neg2 b84)
  have b63 : v 63 := u5x3 h.g21.c2987 b60 b77 b78 (neg2 b96)
  exact u4x4 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57) (neg2 b63)

theorem d15207 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u5x0 (d15187 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : ¬ v 26 := u5x0 (d15201 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b77 : ¬ v 77 := u5x0 (d15205 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b71 : ¬ v 71 := u6x0 (d15206 v h) b77 b78 (neg2 b20) b3 (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u5x0 (d15199 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b27 : ¬ v 27 := u7x1 (d15174 v h) (neg2 b79) (neg2 b80) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b72 : v 72 := u8x0 (d15173 v h) (neg2 b79) b26 (neg2 b17) b71 b69 (neg2 b41) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b111 : ¬ v 111 := u4x1 (d15179 v h) (neg2 b72) b3 (neg2 b225)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d15208 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : ¬ v 3 := u5x0 (d15114 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b20 : v 20 := u5x0 (d15187 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b80 : v 80 := u5x0 (d15199 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d15201 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b77 : ¬ v 77 := u5x0 (d15205 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b71 : ¬ v 71 := u6x0 (d15206 v h) b77 b78 (neg2 b20) b3 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b79 : ¬ v 79 := u5x0 (d15207 v h) (neg2 b41) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b95 : ¬ v 95 := u7x2 (d14921 v h) b78 b79 b111 b77 (neg2 b5) (neg2 b6)
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b18 : v 18 := u5x0 h.g12.c1375 b69 b22 b71 b24
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b72 : v 72 := u8x4 (d12365 v h) (neg2 b41) (neg2 b18) (neg2 b30) b71 b69 (neg2 b17) (neg2 b25)
  exact u3x3 h.g30.c3915 (neg2 b224) (neg2 b72) b3

theorem d15209 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 156 ∨ v 33 ∨ v 155 ∨ v 124 ∨ v 160 ∨ v 125 ∨ v 161 ∨ v 123 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b224 : v 224 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b88 : ¬ v 88 := u3x1 h.g31.c3919 (neg2 b224) b41
  have b84 : ¬ v 84 := u3x1 h.g31.c3918 (neg2 b224) b33
  have b265 : v 265 := u8x2 (d11105 v h) b88 b155 b156 b161 b160 b159 b154
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  exact u5x5 h.g24.c3291 (neg2 b127) b123 b124 b125 b126

theorem d15210 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 33 ∨ v 72 ∨ v 20 ∨ v 71 ∨ ¬ v 79 ∨ ¬ v 77 ∨ ¬ v 26 ∨ v 27 ∨ v 19 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b86 : ¬ v 86 := u3x1 h.g30.c3903 (neg2 b222) b41
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b61 : v 61 := u5x1 h.g20.c2881 b58 (neg2 b94) b71 b72
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b162 : v 162 := u13x6 (d15101 v h) (neg2 b74) b235 b161 b197 b125 b198 b126 b123 b159 b195 b20 b19
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b76 : ¬ v 76 := u3x1 h.g26.c3518 (neg2 b162) b19
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b42)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d15211 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 115 ∨ v 33 ∨ v 72 ∨ v 71 ∨ ¬ v 2 ∨ v 155 ∨ v 124 ∨ v 160 ∨ ¬ v 106 ∨ v 125 ∨ v 161 ∨ v 123 ∨ v 41 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b224 : v 224 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b68 : ¬ v 68 := u3x1 h.g30.c3914 (neg2 b224) b1
  have b88 : ¬ v 88 := u3x1 h.g31.c3919 (neg2 b224) b41
  have b84 : ¬ v 84 := u3x1 h.g31.c3918 (neg2 b224) b33
  have b156 : v 156 := u10x1 (d15209 v h) (neg2 b224) b33 b155 b124 b160 b125 b161 b123 b41
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b37 : v 37 := u5x1 h.g16.c1906 b34 (neg2 b82) b71 b72
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  exact u4x4 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43) (neg2 b45)

theorem d15212 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 33 ∨ v 72 ∨ v 20 ∨ v 71 ∨ ¬ v 79 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b115 : ¬ v 115 := u14x0 (d15210 v h) b33 b72 b20 b71 (neg2 b79) (neg2 b77) (neg2 b26) b27 b19 b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b82 : ¬ v 82 := u3x1 h.g30.c3902 (neg2 b222) b33
  have b86 : ¬ v 86 := u3x1 h.g30.c3903 (neg2 b222) b41
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b169 : ¬ v 169 := u2x0 h.g26.c3557 b86
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b61 : v 61 := u5x1 h.g20.c2881 b58 (neg2 b94) b71 b72
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b87 : v 87 := u4x1 (d11926 v h) b41 b86 (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b172 : ¬ v 172 := u4x0 h.g27.c3581 b169 b170 b171
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b132 : ¬ v 132 := u5x1 h.g39.c5043 b20 b163 b199 b235
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b34 : v 34 := u5x1 h.g35.c4501 b18 b163 b199 b235
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b23 : v 23 := u12x1 (d12812 v h) (neg2 b77) b39 b234 b198 b196 b233 b161 b197 b160 b162 b27
  have b47 : v 47 := u5x2 h.g43.c6014 b31 b132 (neg2 b216) b63
  exact u4x4 h.g5.c444 (neg2 b21) (neg2 b23) (neg2 b45) (neg2 b47)

theorem d15213 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 156 ∨ v 155 ∨ v 160 ∨ v 161 ∨ v 18 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b265 : v 265 := u8x2 (d11105 v h) b88 b155 b156 b161 b160 b159 b154
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d15214 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 72 ∨ v 20 ∨ v 71 ∨ ¬ v 79 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b115 : ¬ v 115 := u14x0 (d15210 v h) b33 b72 b20 b71 (neg2 b79) (neg2 b77) (neg2 b26) b27 b19 b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b224 : ¬ v 224 := u16x0 (d15211 v h) b115 b33 b72 b71 (neg2 b2) b155 b124 b160 (neg2 b106) b125 b161 b123 b41 (neg2 b5) (neg2 b225)
  have b222 : ¬ v 222 := u12x0 (d15212 v h) b33 b72 b20 b71 (neg2 b79) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b87 : ¬ v 87 := u3x1 h.g30.c3911 (neg2 b223) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b37 : v 37 := u5x1 h.g16.c1906 b34 (neg2 b82) b71 b72
  have b43 : ¬ v 43 := u4x2 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b45)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b162 : v 162 := u13x6 (d15101 v h) (neg2 b74) b235 b161 b197 b125 b198 b126 b123 b159 b195 b20 b19
  have b42 : v 42 := u5x2 h.g35.c4519 b18 b34 b199 b235
  have b76 : ¬ v 76 := u3x1 h.g26.c3518 (neg2 b162) b19
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b42)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d15215 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 20 ∨ ¬ v 74 ∨ v 233 ∨ v 125 ∨ v 197 ∨ v 161 ∨ v 123 ∨ v 195 ∨ v 231 ∨ v 19 ∨ v 159 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b235 : v 235 := u13x1 (d15101 v h) (neg2 b74) b161 b197 b125 b198 b162 b126 b123 b159 b195 b20 b19
  exact u4x4 (d12728 v h) (neg2 b235) b231 b233 b234

theorem d15216 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 209 ∨ v 211 ∨ v 175 ∨ v 11 ∨ v 33 ∨ v 155 ∨ v 124 ∨ v 160 ∨ v 125 ∨ v 161 ∨ v 123 ∨ v 18 ∨ v 41 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b86 : ¬ v 86 := u3x1 h.g30.c3903 (neg2 b222) b41
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b359 : ¬ v 359 := u3x0 h.g53.c7247 (neg2 b212) b11
  have b46 : v 46 := u3x2 h.g55.c7396 (neg2 b377) (neg2 b212)
  have b210 : v 210 := u4x2 h.g30.c3838 (neg2 b212) b209 b211
  have b358 : ¬ v 358 := u2x0 h.g53.c7233 b184
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b38 : v 38 := u3x2 h.g29.c3827 (neg2 b210) (neg2 b83)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d15217 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 115 ∨ v 319 ∨ v 22 ∨ v 12 ∨ v 33 ∨ v 124 ∨ v 160 ∨ v 125 ∨ v 161 ∨ v 123 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b224 : v 224 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b88 : ¬ v 88 := u3x1 h.g31.c3919 (neg2 b224) b41
  have b84 : ¬ v 84 := u3x1 h.g31.c3918 (neg2 b224) b33
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  exact u4x4 h.g50.c6917 (neg2 b82) b317 b318 b319

theorem d15219 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 22 ∨ v 12 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b261 : v 261 := u3x2 (d12730 v h) (neg2 b176) b12
  have b265 : v 265 := u4x2 (d11793 v h) (neg2 b176) b22 b12
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  exact u3x3 h.g45.c6465 (neg2 b265) (neg2 b122) b18

theorem d15220 (v : Nat → Prop) (h : Inputs v) : v 223 ∨ v 327 ∨ v 224 ∨ v 115 ∨ v 209 ∨ v 211 ∨ v 11 ∨ v 22 ∨ v 33 ∨ v 76 ∨ v 73 ∨ ¬ v 106 ∨ ¬ v 3 ∨ v 41 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : ¬ v 223 := fun z => rejected (Or.inl z)
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b82 : ¬ v 82 := u3x1 h.g30.c3902 (neg2 b222) b33
  have b86 : ¬ v 86 := u3x1 h.g30.c3903 (neg2 b222) b41
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b212 : v 212 := u2x1 h.g50.c6984 (neg2 b328)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b210 : v 210 := u4x2 h.g30.c3838 (neg2 b212) b209 b211
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b87 : v 87 := u4x1 (d11926 v h) b41 b86 (neg2 b116)
  have b67 : ¬ v 67 := u3x1 h.g29.c3823 (neg2 b210) b11
  have b46 : v 46 := u3x2 h.g29.c3828 (neg2 b210) (neg2 b87)
  have b75 : ¬ v 75 := u3x1 h.g29.c3825 (neg2 b210) b22
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b37 : v 37 := u6x4 (d14620 v h) b67 b115 (neg2 b225) b33 b223
  have b35 : ¬ v 35 := u9x5 (d12444 v h) b67 b33 b68 (neg2 b84) b57 b66 (neg2 b59) (neg2 b94)
  have b38 : ¬ v 38 := u4x1 h.g7.c639 (neg2 b37) (neg2 b45) (neg2 b46)
  exact u5x5 h.g16.c1942 b35 b73 b38 b75 b76

theorem d15221 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 71 ∨ ¬ v 79 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b73 : ¬ v 73 := u3x2 (d15000 v h) b18 (neg2 b74)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b76 : ¬ v 76 := u12x0 (d15215 v h) b20 (neg2 b74) b233 b125 b197 b161 b123 b195 b231 b19 b159
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b72 : v 72 := u11x1 (d15214 v h) b33 b20 b71 (neg2 b79) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b115 : ¬ v 115 := u15x0 (d15216 v h) b209 b211 b175 b11 b33 b155 b124 b160 b125 b161 b123 b18 b41 (neg2 b225)
  have b224 : ¬ v 224 := u12x0 (d15217 v h) b115 b319 b22 b12 b33 b124 b160 b125 b161 b123 b41
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b223 : v 223 := u16x0 (d15220 v h) b327 b224 b115 b209 b211 b11 b22 b33 b76 b73 (neg2 b106) (neg2 b3) b41 (neg2 b6) (neg2 b225)
  have b87 : ¬ v 87 := u3x1 h.g30.c3911 (neg2 b223) b41
  have b83 : ¬ v 83 := u3x1 h.g30.c3910 (neg2 b223) b33
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d15222 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 33 ∨ ¬ v 21 ∨ v 68 ∨ ¬ v 111 ∨ ¬ v 20 ∨ v 155 ∨ v 124 ∨ v 160 ∨ v 125 ∨ v 161 ∨ v 123 ∨ v 41 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b66 : v 66 := u5x2 h.g15.c1819 b33 b37 (neg2 b83) b68
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  exact u2x2 (d12947 v h) (neg2 b66) (neg2 b222)

theorem d15223 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 115 ∨ v 33 ∨ ¬ v 21 ∨ v 68 ∨ ¬ v 111 ∨ ¬ v 20 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b82 : ¬ v 82 := u3x1 h.g30.c3902 (neg2 b222) b33
  have b86 : ¬ v 86 := u3x1 h.g30.c3903 (neg2 b222) b41
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b87 : v 87 := u4x1 (d11926 v h) b41 b86 (neg2 b116)
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b44 : v 44 := u3x2 h.g22.c3181 (neg2 b111) (neg2 b87)
  exact u4x4 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d15224 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 72 ∨ v 68 ∨ ¬ v 111 ∨ ¬ v 20 ∨ v 71 ∨ v 124 ∨ v 160 ∨ ¬ v 106 ∨ v 125 ∨ v 161 ∨ v 123 ∨ v 18 ∨ v 41 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b115 : ¬ v 115 := u14x0 (d15222 v h) b33 (neg2 b21) b68 (neg2 b111) (neg2 b20) b155 b124 b160 b125 b161 b123 b41 (neg2 b225)
  have b224 : ¬ v 224 := u16x0 (d15211 v h) b115 b33 b72 b71 (neg2 b2) b155 b124 b160 (neg2 b106) b125 b161 b123 b41 (neg2 b5) (neg2 b225)
  have b222 : ¬ v 222 := u8x0 (d15223 v h) b115 b33 (neg2 b21) b68 (neg2 b111) (neg2 b20) b41
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b87 : ¬ v 87 := u3x1 h.g30.c3911 (neg2 b223) b41
  have b60 : v 60 := u3x2 h.g22.c3183 (neg2 b111) (neg2 b95)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b57 : ¬ v 57 := u4x2 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b60)
  have b61 : ¬ v 61 := u4x3 h.g6.c495 (neg2 b20) (neg2 b21) (neg2 b60)
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b66 : v 66 := u5x2 h.g20.c2791 b57 b61 b67 b68
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  exact u4x4 (d8280 v h) b1 b116 b115 (neg2 b66)

theorem d15225 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 68 ∨ ¬ v 20 ∨ v 71 ∨ v 124 ∨ v 160 ∨ v 78 ∨ ¬ v 106 ∨ v 125 ∨ v 161 ∨ v 80 ∨ v 123 ∨ v 18 ∨ ¬ v 3 ∨ v 41 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b109 : ¬ v 109 := u3x0 h.g22.c3162 (neg2 b69) b8
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  have b33 : v 33 := u16x0 (d15224 v h) b72 b68 (neg2 b111) (neg2 b20) b71 b124 b160 (neg2 b106) b125 b161 b123 b18 b41 (neg2 b5) (neg2 b225)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  exact u5x5 h.g17.c2065 b36 b37 b78 b39 b80

theorem d15227 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 33 ∨ v 23 ∨ v 155 ∨ v 124 ∨ v 160 ∨ v 125 ∨ v 161 ∨ v 123 ∨ v 350 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b224 : v 224 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g31.c3919 (neg2 b224) b41
  have b84 : ¬ v 84 := u3x1 h.g31.c3918 (neg2 b224) b33
  have b156 : v 156 := u10x1 (d15209 v h) (neg2 b224) b33 b155 b124 b160 b125 b161 b123 b41
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  exact u3x3 h.g45.c6485 (neg2 b267) (neg2 b216) b23

theorem d15228 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 33 ∨ v 203 ∨ v 167 ∨ v 131 ∨ ¬ v 7 ∨ v 31 ∨ ¬ v 14 ∨ v 166 ∨ v 130 ∨ v 202 ∨ v 200 ∨ v 128 ∨ ¬ v 106 ∨ v 27 ∨ v 41 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b82 : ¬ v 82 := u3x1 h.g30.c3902 (neg2 b222) b33
  have b86 : ¬ v 86 := u3x1 h.g30.c3903 (neg2 b222) b41
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b201 : ¬ v 201 := u3x0 h.g29.c3771 (neg2 b94) b60
  have b204 : v 204 := u7x4 (d14986 v h) b132 b31 (neg2 b14) b168 b27 (neg2 b6)
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d15229 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 203 ∨ v 167 ∨ v 131 ∨ v 121 ∨ v 157 ∨ ¬ v 7 ∨ v 31 ∨ v 23 ∨ ¬ v 14 ∨ v 166 ∨ v 130 ∨ v 202 ∨ v 200 ∨ v 128 ∨ v 118 ∨ v 119 ∨ v 155 ∨ v 124 ∨ v 160 ∨ ¬ v 106 ∨ v 125 ∨ v 161 ∨ v 123 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inl z))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b224 : ¬ v 224 := u11x0 (d15227 v h) b33 b23 b155 b124 b160 b125 b161 b123 b350 b41
  have b222 : ¬ v 222 := u18x0 (d15228 v h) b33 b203 b167 b131 (neg2 b7) b31 (neg2 b14) b166 b130 b202 b200 b128 (neg2 b106) b27 b41 (neg2 b5) (neg2 b6)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b87 : ¬ v 87 := u3x1 h.g30.c3911 (neg2 b223) b41
  have b83 : ¬ v 83 := u3x1 h.g30.c3910 (neg2 b223) b33
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d15230 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 79 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b73 : ¬ v 73 := u3x2 (d15000 v h) b18 (neg2 b74)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b80 : ¬ v 80 := u7x2 (d15025 v h) (neg2 b79) (neg2 b77) b27 b19 (neg2 b25) (neg2 b17)
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u9x0 (d15221 v h) b71 (neg2 b79) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b200 : ¬ v 200 := u3x0 h.g29.c3760 (neg2 b77) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b68 : ¬ v 68 := u4x0 (d13174 v h) b23 b13 (neg2 b74)
  have b72 : v 72 := u17x0 (d15225 v h) b68 (neg2 b20) b71 b124 b160 b78 (neg2 b106) b125 b161 b80 b123 b18 (neg2 b3) b41 (neg2 b5) (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b167 : ¬ v 167 := u3x0 h.g26.c3550 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b33 : v 33 := u28x0 (d15229 v h) b203 b167 b131 b121 b157 (neg2 b7) b31 b23 (neg2 b14) b166 b130 b202 b200 b128 b118 b119 b155 b124 b160 (neg2 b106) b125 b161 b123 b27 (neg2 b5) (neg2 b6) (neg2 b225)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  exact u12x12 (d12812 v h) (neg2 b77) b23 b39 b234 b198 b196 b233 b161 b197 b160 b162 b27

theorem d15231 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b80 : ¬ v 80 := u7x2 (d15025 v h) (neg2 b79) (neg2 b77) b27 b19 (neg2 b25) (neg2 b17)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b71 : v 71 := u8x0 (d15230 v h) (neg2 b79) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b76 : ¬ v 76 := u12x0 (d15215 v h) b20 (neg2 b74) b233 b125 b197 b161 b123 b195 b231 b19 b159
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b46 : v 46 := u6x4 (d14517 v h) (neg2 b88) (neg2 b69) b176 (neg2 b71) b12
  have b42 : ¬ v 42 := u4x2 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b46)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b43 : ¬ v 43 := u4x2 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b47)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  exact u5x5 h.g35.c4465 b18 b127 b42 b199 b235

theorem d15232 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 69 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b8 : v 8 := u3x2 h.g22.c3162 (neg2 b109) (neg2 b69)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d15233 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 109 ∨ v 20 ∨ v 111 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  exact u2x2 (d7536 v h) (neg2 b112) b107

theorem d15234 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ ¬ v 11 ∨ ¬ v 110 ∨ ¬ v 8 ∨ v 80 ∨ ¬ v 88 ∨ v 33 ∨ v 233 ∨ v 125 ∨ ¬ v 107 ∨ ¬ v 77 ∨ v 18 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b82 : ¬ v 82 := u3x1 h.g30.c3902 (neg2 b222) b33
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b37 : v 37 := u5x1 h.g17.c2080 b36 b38 (neg2 b83) b80
  have b43 : ¬ v 43 := u4x2 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b45)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b204 : v 204 := u5x3 h.g37.c4792 b27 b132 b43 b59
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b44 : v 44 := u3x2 h.g55.c7394 (neg2 b377) (neg2 b204)
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  exact u4x4 h.g8.c737 (neg2 b42) (neg2 b44) (neg2 b58) (neg2 b60)

theorem d15235 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 88 ∨ v 33 ∨ v 233 ∨ v 125 ∨ ¬ v 69 ∨ v 20 ∨ v 79 ∨ ¬ v 77 ∨ v 18 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b74 : ¬ v 74 := u5x0 (d15233 v h) b109 b20 b111 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1228 (neg2 b69) (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b222 : ¬ v 222 := u16x0 (d15234 v h) (neg2 b11) (neg2 b110) (neg2 b8) b80 (neg2 b88) b33 b233 b125 (neg2 b107) (neg2 b77) b18 b27 (neg2 b5) (neg2 b6) (neg2 b225)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b83 : ¬ v 83 := u3x1 h.g30.c3910 (neg2 b223) b33
  have b59 : v 59 := u3x2 h.g22.c3150 (neg2 b107) (neg2 b95)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b61 : v 61 := u5x1 h.g21.c3052 b60 b62 b79 b80
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b36 : v 36 := u3x2 h.g22.c3172 (neg2 b110) (neg2 b82)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  exact u4x4 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b42) (neg2 b44)

theorem d15236 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 23 ∨ v 235 ∨ v 163 ∨ ¬ v 31 ∨ v 18 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : v 55 := u5x3 h.g43.c5916 b23 b127 b163 b235
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  exact u4x4 h.g6.c572 (neg2 b26) (neg2 b31) (neg2 b50) (neg2 b55)

theorem d15237 (v : Nat → Prop) (h : Inputs v) : v 160 ∨ v 33 ∨ v 155 ∨ v 161 ∨ v 197 ∨ v 233 ∨ v 125 ∨ ¬ v 69 ∨ v 20 ∨ v 79 ∨ ¬ v 77 ∨ ¬ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : ¬ v 160 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b74 : ¬ v 74 := u5x0 (d15233 v h) b109 b20 b111 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b80 : v 80 := u14x0 (d15235 v h) (neg2 b88) b33 b233 b125 (neg2 b69) b20 b79 (neg2 b77) b18 b27 (neg2 b5) (neg2 b6) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b127 : v 127 := u7x0 (d15236 v h) b23 b235 b163 (neg2 b31) b18 (neg2 b26)
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b83 : ¬ v 83 := u5x1 (d14874 v h) b33 (neg2 b82) b224 (neg2 b225)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b196 : v 196 := u12x5 (d12812 v h) (neg2 b77) b23 b39 b234 b198 b233 b161 b197 b160 b162 b27
  have b49 : ¬ v 49 := u7x1 (d11736 v h) (neg2 b31) b163 b235 (neg2 b17) b39 (neg2 b25)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  exact u3x3 h.g23.c3207 (neg2 b114) (neg2 b90) b49

theorem d15238 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 235 ∨ ¬ v 31 ∨ ¬ v 42 ∨ ¬ v 26 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : ¬ v 47 := u4x3 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b42)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b199 : v 199 := u5x3 h.g43.c5928 b23 b127 b47 b235
  have b55 : v 55 := u5x3 h.g43.c5934 b23 b127 b47 b235
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  have b49 : ¬ v 49 := u4x2 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b55)
  have b50 : ¬ v 50 := u4x2 h.g6.c572 (neg2 b26) (neg2 b31) (neg2 b55)
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d15239 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ v 233 ∨ v 125 ∨ v 74 ∨ v 109 ∨ v 111 ∨ ¬ v 77 ∨ ¬ v 26 ∨ v 27 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inl z))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b78 : ¬ v 78 := u3x1 h.g26.c3503 (neg2 b160) b27
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : v 127 := u9x0 (d15238 v h) b235 (neg2 b31) (neg2 b42) (neg2 b26) b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b43 : v 43 := u3x2 h.g23.c3272 (neg2 b124) (neg2 b86)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b35 : v 35 := u3x2 h.g26.c3504 (neg2 b160) (neg2 b82)
  exact u4x4 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42) (neg2 b43)

theorem d15240 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 20 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b79 : ¬ v 79 := u7x0 (d15231 v h) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b74 : ¬ v 74 := u5x0 (d15233 v h) b109 b20 b111 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b160 : ¬ v 160 := u13x0 (d15239 v h) b233 b125 b74 b109 b111 (neg2 b77) (neg2 b26) b27 b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b33 : v 33 := u16x1 (d15237 v h) b160 b155 b161 b197 b233 b125 (neg2 b69) b20 b79 (neg2 b77) (neg2 b26) b27 (neg2 b5) (neg2 b6) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d15241 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 222 ∨ v 80 ∨ v 33 ∨ ¬ v 88 ∨ v 233 ∨ v 125 ∨ ¬ v 107 ∨ ¬ v 70 ∨ v 79 ∨ ¬ v 77 ∨ v 18 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b11 : ¬ v 11 := u16x1 (d15234 v h) (neg2 b222) (neg2 b110) (neg2 b8) b80 (neg2 b88) b33 b233 b125 (neg2 b107) (neg2 b77) b18 b27 (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d15242 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 80 ∨ v 33 ∨ ¬ v 88 ∨ ¬ v 107 ∨ v 30 ∨ ¬ v 70 ∨ v 20 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b69 : ¬ v 69 := u8x0 (d15240 v h) b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b79 : ¬ v 79 := u7x0 (d15231 v h) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b110 : ¬ v 110 := u16x0 (d15241 v h) (neg2 b222) b80 b33 (neg2 b88) b233 b125 (neg2 b107) (neg2 b70) b79 (neg2 b77) b18 b27 (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b261 : ¬ v 261 := u11x2 (d12800 v h) b18 (neg2 b58) (neg2 b7) b298 b354 b382 b8 b326 (neg2 b5) b27
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b31 : v 31 := u5x3 h.g15.c1758 b27 b29 b30 b76
  have b63 : v 63 := u12x0 (d12188 v h) b57 (neg2 b10) (neg2 b158) (neg2 b5) b156 b76 b155 (neg2 b58) (neg2 b6) b73 (neg2 b94)
  exact u4x4 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58) (neg2 b63)

theorem d15243 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 226 ∨ ¬ v 45 ∨ ¬ v 82 ∨ ¬ v 59 ∨ v 67 ∨ v 80 ∨ v 33 ∨ ¬ v 377 ∨ ¬ v 88 ∨ v 156 ∨ v 228 ∨ v 227 ∨ v 155 ∨ v 71 ∨ v 72 ∨ v 69 ∨ v 79 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b61 : v 61 := u5x1 h.g21.c3052 b60 b62 b79 b80
  have b58 : v 58 := u5x0 h.g20.c2836 b69 b62 b71 b72
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b68 : v 68 := u5x4 h.g15.c1825 b33 b37 (neg2 b82) b67
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b158 : v 158 := u4x1 h.g34.c4365 b122 b194 b230
  exact u5x5 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158) b155

theorem d15244 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 33 ∨ ¬ v 88 ∨ v 71 ∨ v 72 ∨ v 20 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b69 : ¬ v 69 := u8x0 (d15240 v h) b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b74 : ¬ v 74 := u5x2 h.g12.c1364 b18 b69 b71 b72
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b70 : v 70 := u4x1 h.g10.c1029 b69 b71 b72
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b79 : ¬ v 79 := u7x0 (d15231 v h) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b222 : ¬ v 222 := u14x0 (d15242 v h) b80 b33 (neg2 b88) (neg2 b107) b30 (neg2 b70) b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b83 : ¬ v 83 := u3x1 h.g30.c3910 (neg2 b223) b33
  have b59 : v 59 := u3x2 h.g22.c3150 (neg2 b107) (neg2 b95)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b94 : ¬ v 94 := u3x1 h.g23.c3208 (neg2 b114) b57
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b8 : ¬ v 8 := u20x0 (d15243 v h) b226 (neg2 b45) (neg2 b82) (neg2 b59) b67 b80 b33 (neg2 b377) (neg2 b88) b156 b228 b227 b155 b71 b72 b69 b79 (neg2 b5) (neg2 b6)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b43 : ¬ v 43 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b45)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b78 : v 78 := u5x2 h.g13.c1490 b20 b21 b79 b80
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3793 (neg2 b78) b29
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b172 : v 172 := u7x3 (d13588 v h) b9 b206 b242 b241 b205 (neg2 b68)
  have b127 : v 127 := u5x1 h.g40.c5269 b21 (neg2 b172) b199 b235
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  exact u5x5 h.g24.c3291 (neg2 b127) b123 b124 b125 b126

theorem d15245 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 160 ∨ v 71 ∨ v 72 ∨ v 20 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b69 : ¬ v 69 := u8x0 (d15240 v h) b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b74 : ¬ v 74 := u5x2 h.g12.c1364 b18 b69 b71 b72
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b70 : v 70 := u4x1 h.g10.c1029 b69 b71 b72
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b80 : v 80 := u12x0 (d15244 v h) b33 (neg2 b88) b71 b72 b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b127 : v 127 := u7x0 (d15236 v h) b23 b235 b163 (neg2 b31) b18 (neg2 b26)
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b83 : ¬ v 83 := u5x1 (d14874 v h) b33 (neg2 b82) b224 (neg2 b225)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b196 : v 196 := u12x5 (d12812 v h) (neg2 b77) b23 b39 b234 b198 b233 b161 b197 b160 b162 b27
  have b49 : ¬ v 49 := u7x1 (d11736 v h) (neg2 b31) b163 b235 (neg2 b17) b39 (neg2 b25)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  exact u3x3 h.g23.c3207 (neg2 b114) (neg2 b90) b49

theorem d15246 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 71 ∨ v 72 ∨ v 69 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  exact u5x5 h.g15.c1861 b34 b69 b38 b71 b72

theorem d15247 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 8 ∨ v 78 ∨ ¬ v 70 ∨ v 20 ∨ v 79 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17) (neg2 b21)

theorem d15248 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 72 ∨ v 20 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u8x0 (d15240 v h) b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b79 : ¬ v 79 := u7x0 (d15231 v h) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b74 : ¬ v 74 := u5x2 h.g12.c1364 b18 b69 b71 b72
  have b70 : v 70 := u4x1 h.g10.c1029 b69 b71 b72
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b33 : ¬ v 33 := u7x0 (d15246 v h) b71 b72 b69 (neg2 b26) (neg2 b25) (neg2 b17)
  have b160 : v 160 := u11x1 (d15245 v h) b33 b71 b72 b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b78 : ¬ v 78 := u3x1 h.g26.c3503 (neg2 b160) b27
  have b109 : v 109 := u13x4 (d15239 v h) (neg2 b160) b233 b125 b74 b111 (neg2 b77) (neg2 b26) b27 b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b80 : v 80 := u8x0 (d15247 v h) b8 b78 (neg2 b70) b20 b79 (neg2 b3) (neg2 b17)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : v 127 := u9x0 (d15238 v h) b235 (neg2 b31) (neg2 b42) (neg2 b26) b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b43 : v 43 := u3x2 h.g23.c3272 (neg2 b124) (neg2 b86)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b35 : v 35 := u3x2 h.g26.c3504 (neg2 b160) (neg2 b82)
  exact u4x4 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42) (neg2 b43)

theorem d15249 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 124 ∨ v 241 ∨ v 66 ∨ ¬ v 59 ∨ v 67 ∨ v 80 ∨ ¬ v 88 ∨ ¬ v 71 ∨ ¬ v 75 ∨ ¬ v 70 ∨ v 20 ∨ v 79 ∨ v 123 ∨ v 231 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b10 : v 10 := u5x1 h.g12.c1258 b8 (neg2 b70) (neg2 b71) b80
  have b78 : v 78 := u8x2 (d15247 v h) b80 b8 (neg2 b70) b20 b79 (neg2 b3) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b43 : ¬ v 43 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b45)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3793 (neg2 b78) b29
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b172 : v 172 := u7x3 (d13588 v h) b9 b206 b242 b241 b205 (neg2 b68)
  exact u5x5 h.g40.c5269 b21 b127 (neg2 b172) b199 b235

theorem d15250 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 82 ∨ ¬ v 59 ∨ v 67 ∨ ¬ v 95 ∨ v 80 ∨ v 33 ∨ v 12 ∨ ¬ v 71 ∨ v 72 ∨ v 69 ∨ v 79 ∨ v 4 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b61 : v 61 := u5x1 h.g21.c3052 b60 b62 b79 b80
  have b58 : v 58 := u5x0 h.g20.c2839 b69 b62 (neg2 b95) b72
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b2 : ¬ v 2 := u4x0 h.g2.c176 (neg2 b5) (neg2 b58) (neg2 b59)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b194 : ¬ v 194 := u7x2 (d14013 v h) (neg2 b71) (neg2 b58) b10 b4 (neg2 b61) b2
  have b68 : v 68 := u5x4 h.g15.c1825 b33 b37 (neg2 b82) b67
  have b158 : v 158 := u5x2 h.g41.c5506 b12 b122 b194 b62
  exact u5x5 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158) b155

theorem d15251 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 33 ∨ ¬ v 88 ∨ v 72 ∨ v 20 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b69 : ¬ v 69 := u8x0 (d15240 v h) b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b71 : v 71 := u9x0 (d15248 v h) b72 b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u7x0 (d15231 v h) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b222 : ¬ v 222 := u14x0 (d15242 v h) b80 b33 (neg2 b88) (neg2 b107) b30 (neg2 b70) b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b83 : ¬ v 83 := u3x1 h.g30.c3910 (neg2 b223) b33
  have b59 : v 59 := u3x2 h.g22.c3150 (neg2 b107) (neg2 b95)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b94 : ¬ v 94 := u3x1 h.g23.c3208 (neg2 b114) b57
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b8 : ¬ v 8 := u15x0 (d15250 v h) (neg2 b82) (neg2 b59) b67 (neg2 b95) b80 b33 b12 (neg2 b71) b72 b69 b79 b4 (neg2 b5) (neg2 b6)
  have b78 : v 78 := u8x2 (d15247 v h) b80 b8 (neg2 b70) b20 b79 (neg2 b3) (neg2 b17)
  have b124 : v 124 := u19x1 (d15249 v h) b8 b241 b66 (neg2 b59) b67 b80 (neg2 b88) (neg2 b71) (neg2 b75) (neg2 b70) b20 b79 b123 b231 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  exact u3x3 h.g23.c3271 (neg2 b124) (neg2 b78) b27

theorem d15252 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 174 ∨ v 246 ∨ v 210 ∨ v 138 ∨ v 30 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inl z))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  exact u10x10 (d11506 v h) (neg2 b77) b138 b210 b174 b246 b175 b211 b139 b247 b30

theorem d15253 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 72 ∨ v 20 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b69 : ¬ v 69 := u8x0 (d15240 v h) b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b71 : v 71 := u9x0 (d15248 v h) b72 b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b80 : ¬ v 80 := u7x0 (d15252 v h) b174 b246 b210 b138 b30 (neg2 b77)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b33 : v 33 := u11x1 (d15251 v h) b80 (neg2 b88) b72 b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d15254 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 20 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b69 : ¬ v 69 := u8x0 (d15240 v h) b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b79 : ¬ v 79 := u7x0 (d15231 v h) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b71 : v 71 := u9x0 (d15248 v h) b72 b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b80 : ¬ v 80 := u7x0 (d15252 v h) b174 b246 b210 b138 b30 (neg2 b77)
  have b88 : ¬ v 88 := u9x0 (d15253 v h) b72 b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b160 : v 160 := u7x3 (d15213 v h) b88 b156 b155 b161 b18 b85
  have b78 : ¬ v 78 := u3x1 h.g26.c3503 (neg2 b160) b27
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b8 : v 8 := u8x1 (d15247 v h) b80 b78 (neg2 b70) b20 b79 (neg2 b3) (neg2 b17)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d15255 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b69 : ¬ v 69 := u8x0 (d15240 v h) b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b72 : v 72 := u8x0 (d15254 v h) b20 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b118 : v 118 := u5x1 h.g23.c3258 (neg2 b122) b119 b120 b121
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b73 : ¬ v 73 := u3x1 h.g23.c3229 (neg2 b118) b18
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b226 : ¬ v 226 := u3x0 h.g31.c3927 (neg2 b81) b34
  have b190 : ¬ v 190 := u3x0 h.g28.c3695 (neg2 b81) b34
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d15256 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 69 ∨ v 8 ∨ v 79 ∨ v 105 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u5x2 h.g11.c1228 b8 (neg2 b69) b79 b80
  have b78 : v 78 := u5x2 h.g11.c1219 b8 (neg2 b69) b79 b80
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d15257 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 160 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u7x0 (d15255 v h) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b79 : ¬ v 79 := u7x0 (d15231 v h) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b80 : v 80 := u6x0 (d15256 v h) (neg2 b69) b8 b79 b105 b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b14 : ¬ v 14 := u8x0 (d15021 v h) (neg2 b77) (neg2 b80) (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b78 : ¬ v 78 := u5x0 (d15012 v h) (neg2 b77) (neg2 b80) b27 b19
  have b16 : v 16 := u5x4 h.g11.c1227 b8 (neg2 b69) b78 b14
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b74 : ¬ v 74 := u4x1 (d10805 v h) b24 (neg2 b75) b15
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b127 : v 127 := u7x0 (d15236 v h) b23 b235 b163 (neg2 b31) b18 (neg2 b26)
  have b44 : v 44 := u3x2 h.g23.c3189 (neg2 b112) (neg2 b88)
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b39 : v 39 := u5x1 h.g43.c5964 b23 b163 b199 b235
  exact u4x4 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34) (neg2 b39)

theorem d15258 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 205 ∨ v 241 ∨ v 169 ∨ v 170 ∨ v 242 ∨ v 206 ∨ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b171 : ¬ v 171 := u3x0 h.g27.c3574 (neg2 b68) b9
  have b172 : v 172 := u7x3 (d13588 v h) b9 b206 b242 b241 b205 (neg2 b68)
  exact u4x4 h.g27.c3581 (neg2 b172) b169 b170 b171

theorem d15259 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 68 ∨ ¬ v 10 ∨ v 33 ∨ v 224 ∨ ¬ v 107 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  exact u5x5 h.g15.c1819 b33 b37 b66 (neg2 b83) b68

theorem d15260 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 10 ∨ v 33 ∨ v 224 ∨ v 116 ∨ ¬ v 107 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b83 : ¬ v 83 := u8x0 (d15259 v h) b68 (neg2 b10) b33 b224 (neg2 b107) (neg2 b6) (neg2 b225)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b59 : v 59 := u3x2 h.g22.c3150 (neg2 b107) (neg2 b95)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  exact u5x5 h.g20.c2794 b57 b61 b66 (neg2 b95) b68

theorem d15261 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 68 ∨ v 170 ∨ v 242 ∨ v 206 ∨ v 29 ∨ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b169 : ¬ v 169 := u3x0 h.g26.c3561 (neg2 b78) b29
  have b241 : ¬ v 241 := u3x0 h.g32.c4025 (neg2 b78) b29
  have b205 : ¬ v 205 := u3x0 h.g29.c3793 (neg2 b78) b29
  exact u8x8 (d15258 v h) (neg2 b68) b205 b241 b169 b170 b242 b206 b9

theorem d15262 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 78 ∨ ¬ v 68 ∨ ¬ v 109 ∨ ¬ v 10 ∨ v 80 ∨ v 33 ∨ ¬ v 220 ∨ ¬ v 107 ∨ v 79 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b89 : ¬ v 89 := u3x1 h.g22.c3166 (neg2 b109) b52
  have b53 : v 53 := u5x1 h.g20.c2709 b52 b78 b79 b80
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b49 : ¬ v 49 := u4x2 h.g3.c312 (neg2 b3) (neg2 b10) (neg2 b53)
  have b51 : ¬ v 51 := u4x2 h.g3.c323 (neg2 b6) (neg2 b10) (neg2 b53)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b218 : v 218 := u4x2 h.g30.c3888 (neg2 b220) b217 b219
  have b90 : v 90 := u2x1 h.g30.c3872 (neg2 b218)
  have b222 : ¬ v 222 := u3x0 h.g30.c3904 (neg2 b90) b49
  have b114 : ¬ v 114 := u3x0 h.g23.c3207 (neg2 b90) b49
  exact u5x5 (d14709 v h) (neg2 b68) b222 b114 b33 (neg2 b225)

theorem d15263 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 52 ∨ ¬ v 68 ∨ ¬ v 7 ∨ ¬ v 75 ∨ v 69 ∨ ¬ v 20 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b139 : ¬ v 139 := u3x0 h.g24.c3367 (neg2 b68) b11
  have b247 : ¬ v 247 := u3x0 h.g32.c4063 (neg2 b68) b11
  have b175 : ¬ v 175 := u3x0 h.g27.c3599 (neg2 b68) b11
  have b211 : ¬ v 211 := u3x0 h.g30.c3831 (neg2 b68) b11
  have b2 : v 2 := u4x3 (d13565 v h) (neg2 b68) b4 b11
  have b71 : v 71 := u8x4 (d12643 v h) (neg2 b52) b72 (neg2 b22) b69 (neg2 b7) (neg2 b20) (neg2 b2)
  have b138 : ¬ v 138 := u3x0 h.g24.c3360 (neg2 b71) b12
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  exact u10x10 (d11506 v h) (neg2 b77) b138 b210 b174 b246 b175 b211 b139 b247 b30

theorem d15264 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 33 ∨ v 160 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b69 : ¬ v 69 := u8x0 (d15257 v h) b160 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b20 : v 20 := u7x0 (d15255 v h) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b79 : ¬ v 79 := u7x0 (d15231 v h) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b68 : v 68 := u9x0 (d15260 v h) (neg2 b10) b33 b224 b116 (neg2 b107) (neg2 b3) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u7x0 (d15261 v h) (neg2 b68) b170 b242 b206 b29 b9
  have b52 : v 52 := u13x0 (d15262 v h) b78 (neg2 b68) (neg2 b109) (neg2 b10) b80 b33 (neg2 b220) (neg2 b107) b79 (neg2 b3) (neg2 b6) (neg2 b225)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b49 : ¬ v 49 := u4x2 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b52)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b72 : v 72 := u12x0 (d15263 v h) (neg2 b52) (neg2 b68) (neg2 b7) (neg2 b75) b69 (neg2 b20) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b17)
  have b218 : v 218 := u4x2 h.g30.c3888 (neg2 b220) b217 b219
  have b2 : v 2 := u4x3 (d13114 v h) b4 (neg2 b72) b156
  have b90 : v 90 := u2x1 h.g30.c3872 (neg2 b218)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  exact u3x3 (d12737 v h) b50 b101 (neg2 b90)

theorem d15265 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 160 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b69 : ¬ v 69 := u8x0 (d15257 v h) b160 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b80 : v 80 := u9x0 (d15264 v h) b33 b160 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b127 : v 127 := u7x0 (d15236 v h) b23 b235 b163 (neg2 b31) b18 (neg2 b26)
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b83 : ¬ v 83 := u5x1 (d14874 v h) b33 (neg2 b82) b224 (neg2 b225)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b196 : v 196 := u12x5 (d12812 v h) (neg2 b77) b23 b39 b234 b198 b233 b161 b197 b160 b162 b27
  have b49 : ¬ v 49 := u7x1 (d11736 v h) (neg2 b31) b163 b235 (neg2 b17) b39 (neg2 b25)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  exact u3x3 h.g23.c3207 (neg2 b114) (neg2 b90) b49

theorem d15266 (v : Nat → Prop) (h : Inputs v) : v 160 ∨ ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : ¬ v 160 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b69 : ¬ v 69 := u8x0 (d15257 v h) b160 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b33 : v 33 := u8x0 (d15265 v h) b160 (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d15267 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 10 ∨ v 68 ∨ v 33 ∨ ¬ v 107 ∨ ¬ v 3 ∨ v 41 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  exact u9x9 (d15260 v h) b68 (neg2 b10) b33 b224 b116 (neg2 b107) (neg2 b3) (neg2 b6) (neg2 b225)

theorem d15268 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 7 ∨ ¬ v 42 ∨ v 8 ∨ v 18 ∨ v 27 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d15269 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b79 : ¬ v 79 := u7x0 (d15231 v h) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u7x0 (d15255 v h) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b160 : v 160 := u7x0 (d15266 v h) (neg2 b77) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b74 : ¬ v 74 := u3x1 h.g26.c3502 (neg2 b160) b19
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b109 : v 109 := u13x4 (d15239 v h) (neg2 b160) b233 b125 b74 b111 (neg2 b77) (neg2 b26) b27 b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b261 : ¬ v 261 := u13x0 (d15268 v h) (neg2 b7) (neg2 b42) b8 b18 b27 b378 b322 b350 b376 b348 b320 b85
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b33 : v 33 := u3x2 h.g30.c3910 (neg2 b223) (neg2 b83)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d15272 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 250 ∨ v 214 ∨ v 178 ∨ v 13 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b180 : v 180 := u6x2 (d8401 v h) (neg2 b68) b214 b250 b13 b249
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  exact u4x4 h.g27.c3631 (neg2 b180) b177 b178 b179

theorem d15274 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 250 ∨ v 214 ∨ v 178 ∨ v 23 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d15275 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 29 ∨ v 68 ∨ v 224 ∨ v 101 ∨ v 33 ∨ ¬ v 26 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b67 : v 67 := u5x3 h.g15.c1825 b33 b37 (neg2 b82) b68
  exact u3x3 h.g30.c3906 (neg2 b223) (neg2 b67) b1

theorem d15276 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ ¬ v 29 ∨ v 68 ∨ v 224 ∨ v 101 ∨ v 33 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b82 : ¬ v 82 := u8x0 (d15275 v h) (neg2 b29) b68 b224 b101 b33 (neg2 b26) (neg2 b225)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d15277 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 70 ∨ v 80 ∨ ¬ v 79 ∨ v 107 ∨ v 160 ∨ v 33 ∨ v 20 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b74 : ¬ v 74 := u9x0 (d15072 v h) b20 b80 b77 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b78 : v 78 := u5x2 h.g13.c1442 b20 b77 b23 b80
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b224 : ¬ v 224 := u11x0 (d15227 v h) b33 b23 b155 b124 b160 b125 b161 b123 b350 b41
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b68 : ¬ v 68 := u6x0 (d15272 v h) b250 b214 b178 b13 b177
  have b76 : ¬ v 76 := u6x0 (d15274 v h) b250 b214 b178 b23 b13
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b116 : v 116 := u9x0 (d15276 v h) (neg2 b29) b68 b224 b101 b33 (neg2 b26) (neg2 b25) (neg2 b225)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b39 : v 39 := u6x5 (d11343 v h) (neg2 b84) b250 b214 b178 b13
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b35 : ¬ v 35 := u4x2 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b39)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b37 : v 37 := u5x1 h.g16.c1978 b35 b74 b75 b76
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u5x5 h.g35.c4501 b18 b34 b163 b199 b235

theorem d15278 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 218 ∨ v 114 ∨ v 78 ∨ v 217 ∨ ¬ v 8 ∨ v 80 ∨ v 77 ∨ ¬ v 3 ∨ v 378 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b91 : v 91 := u2x1 h.g30.c3880 (neg2 b219)
  have b52 : v 52 := u5x0 h.g20.c2658 b77 b78 (neg2 b91) b80
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  exact u4x4 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49) (neg2 b52)

theorem d15279 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 166 ∨ ¬ v 8 ∨ v 80 ∨ v 107 ∨ v 20 ∨ v 77 ∨ v 18 ∨ v 27 ∨ ¬ v 3 ∨ v 378 ∨ v 41 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b217 : ¬ v 217 := u4x0 (d10790 v h) (neg2 b6) (neg2 b69) (neg2 b5)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b165 : ¬ v 165 := u3x0 h.g26.c3535 (neg2 b74) b20
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b51 : ¬ v 51 := u8x0 (d12459 v h) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b88 : ¬ v 88 := u11x0 (d15278 v h) b218 b114 b78 b217 (neg2 b8) b80 b77 (neg2 b3) b378 b41
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b59 : v 59 := u5x4 h.g38.c4834 b27 b35 b168 b51
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d15280 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 78 ∨ v 74 ∨ v 236 ∨ v 200 ∨ v 132 ∨ v 28 ∨ ¬ v 79 ∨ v 20 ∨ v 27 ∨ v 164 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b76 : v 76 := u5x4 h.g15.c1746 b27 b29 (neg2 b78) (neg2 b79)
  have b204 : ¬ v 204 := u9x2 (d15105 v h) (neg2 b79) b29 b201 b74 b200 b28 b20 b27
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  exact u10x10 (d12972 v h) (neg2 b78) b28 b167 b239 b204 b166 b238 b236 b164 b132

theorem d15281 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 224 ∨ v 116 ∨ v 101 ∨ v 7 ∨ v 28 ∨ ¬ v 79 ∨ v 33 ∨ v 20 ∨ ¬ v 26 ∨ v 27 ∨ v 164 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b29 : v 29 := u11x0 (d15280 v h) (neg2 b78) b74 b236 b200 b132 b28 (neg2 b79) b20 b27 b164
  have b68 : v 68 := u9x2 (d15276 v h) b116 (neg2 b29) b224 b101 b33 (neg2 b26) (neg2 b25) (neg2 b225)
  have b239 : ¬ v 239 := u3x0 h.g32.c4013 (neg2 b68) b7
  have b167 : ¬ v 167 := u3x0 h.g26.c3549 (neg2 b68) b7
  have b203 : ¬ v 203 := u3x0 h.g29.c3781 (neg2 b68) b7
  have b204 : v 204 := u10x4 (d12972 v h) (neg2 b78) b28 b167 b239 b166 b238 b236 b164 b132
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d15282 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 217 ∨ v 78 ∨ ¬ v 88 ∨ v 231 ∨ v 101 ∨ ¬ v 8 ∨ ¬ v 70 ∨ v 80 ∨ ¬ v 79 ∨ v 160 ∨ v 77 ∨ ¬ v 26 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ v 378 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b32 : v 32 := u5x4 h.g15.c1739 b27 b29 b74 (neg2 b79)
  have b76 : v 76 := u5x4 h.g15.c1737 b27 b29 b74 (neg2 b79)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b114 : v 114 := u11x2 (d15278 v h) (neg2 b88) b218 b78 b217 (neg2 b8) b80 b77 (neg2 b3) b378 b41
  have b40 : v 40 := u5x1 h.g44.c6292 b24 b163 (neg2 b220) b235
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b34 : ¬ v 34 := u4x2 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b40)
  exact u3x3 (d12727 v h) b34 b101 (neg2 b82)

theorem d15283 (v : Nat → Prop) (h : Inputs v) : v 114 ∨ ¬ v 68 ∨ v 217 ∨ v 78 ∨ ¬ v 88 ∨ v 101 ∨ ¬ v 8 ∨ v 80 ∨ v 33 ∨ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : ¬ v 114 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b218 : v 218 := u11x1 (d15278 v h) (neg2 b88) b114 b78 b217 (neg2 b8) b80 b77 (neg2 b3) b378 b41
  have b222 : v 222 := u5x1 (d14709 v h) (neg2 b68) b114 b33 (neg2 b225)
  have b90 : v 90 := u2x1 h.g30.c3872 (neg2 b218)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b49 : v 49 := u3x2 h.g30.c3904 (neg2 b222) (neg2 b90)
  exact u4x4 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d15284 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 105 ∨ v 101 ∨ ¬ v 8 ∨ ¬ v 70 ∨ v 80 ∨ ¬ v 79 ∨ v 160 ∨ v 33 ∨ v 20 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b78 : ¬ v 78 := u14x0 (d15281 v h) b224 b116 b101 b7 b28 (neg2 b79) b33 b20 (neg2 b26) b27 b164 (neg2 b25) (neg2 b225)
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b51 : ¬ v 51 := u8x0 (d12459 v h) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77
  have b89 : ¬ v 89 := u3x1 h.g22.c3133 (neg2 b105) b51
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b29 : v 29 := u20x0 (d15282 v h) b217 b78 (neg2 b88) b231 b101 (neg2 b8) (neg2 b70) b80 (neg2 b79) b160 b77 (neg2 b26) b27 b19 (neg2 b3) b378 b41 (neg2 b25) (neg2 b17)
  have b68 : v 68 := u9x2 (d15276 v h) b116 (neg2 b29) b224 b101 b33 (neg2 b26) (neg2 b25) (neg2 b225)
  have b167 : ¬ v 167 := u3x0 h.g26.c3549 (neg2 b68) b7
  have b114 : v 114 := u15x0 (d15283 v h) (neg2 b68) b217 b78 (neg2 b88) b101 (neg2 b8) b80 b33 b77 (neg2 b26) (neg2 b3) b41 (neg2 b25) (neg2 b225)
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b86 : ¬ v 86 := u3x1 h.g23.c3206 (neg2 b114) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b59 : v 59 := u5x4 h.g38.c4834 b27 b35 b168 b51
  have b60 : v 60 := u5x0 h.g21.c2983 b77 b78 (neg2 b95) b80
  exact u4x4 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59) (neg2 b60)

theorem d15285 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 266 ∨ v 167 ∨ v 74 ∨ v 7 ∨ v 28 ∨ ¬ v 79 ∨ v 20 ∨ v 27 ∨ ¬ v 3 ∨ v 164 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b29 : v 29 := u11x0 (d15280 v h) (neg2 b78) b74 b236 b200 b132 b28 (neg2 b79) b20 b27 b164
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b265 : v 265 := u6x0 (d12257 v h) b266 b276 b273 b10 b21
  have b172 : ¬ v 172 := u7x2 (d15092 v h) (neg2 b29) b270 b269 (neg2 b3) (neg2 b25) (neg2 b17)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d15286 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 80 ∨ ¬ v 79 ∨ v 107 ∨ v 160 ∨ v 33 ∨ v 20 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b8 : v 8 := u13x0 (d15277 v h) (neg2 b70) b80 (neg2 b79) b107 b160 b33 b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b101 : ¬ v 101 := u14x0 (d15279 v h) b166 (neg2 b8) b80 b107 b20 b77 b18 b27 (neg2 b3) b378 b41 (neg2 b5) (neg2 b6)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b88 : ¬ v 88 := u15x0 (d15284 v h) (neg2 b105) b101 (neg2 b8) (neg2 b70) b80 (neg2 b79) b160 b33 b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b156 : v 156 := u7x1 (d15213 v h) b88 b155 b160 b161 b18 b85
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b78 : ¬ v 78 := u13x0 (d15285 v h) b266 b167 b74 b7 b28 (neg2 b79) b20 b27 (neg2 b3) b164 (neg2 b25) (neg2 b225)
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b51 : ¬ v 51 := u8x0 (d12459 v h) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b59 : v 59 := u5x4 h.g38.c4852 b27 b35 b43 b51
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b63 : ¬ v 63 := u4x3 h.g2.c185 (neg2 b5) (neg2 b13) (neg2 b59)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d15287 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 79 ∨ v 107 ∨ v 160 ∨ v 33 ∨ v 20 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b70 : ¬ v 70 := u12x0 (d15286 v h) b80 (neg2 b79) b107 b160 b33 b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b8 : v 8 := u9x4 (d15072 v h) (neg2 b74) b20 b80 b77 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b166 : v 166 := u14x1 (d15279 v h) (neg2 b101) (neg2 b8) b80 b107 b20 b77 b18 b27 (neg2 b3) b378 b41 (neg2 b5) (neg2 b6)
  exact u3x3 h.g26.c3544 (neg2 b166) (neg2 b79) b28

theorem d15288 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 163 ∨ ¬ v 80 ∨ ¬ v 79 ∨ v 123 ∨ ¬ v 26 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b74 : v 74 := u5x2 h.g14.c1684 b27 b73 (neg2 b79) (neg2 b80)
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b54 : v 54 := u5x3 h.g42.c5592 b22 b127 b163 (neg2 b248)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  exact u4x4 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49) (neg2 b54)

theorem d15289 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 107 ∨ v 160 ∨ v 33 ∨ v 20 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b80 : v 80 := u11x0 (d15287 v h) (neg2 b79) b107 b160 b33 b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b101 : ¬ v 101 := u11x0 (d15288 v h) b163 (neg2 b80) (neg2 b79) b123 (neg2 b26) b27 b19 (neg2 b3) (neg2 b25) (neg2 b17)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b29 : v 29 := u5x1 h.g15.c1738 b27 b74 (neg2 b79) (neg2 b80)
  have b73 : v 73 := u5x1 h.g14.c1684 b27 b74 (neg2 b79) (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b265 : v 265 := u6x0 (d12257 v h) b266 b276 b273 b10 b21
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : ¬ v 208 := u5x3 h.g40.c5317 b21 b37 b163 b235
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d15290 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 8 ∨ v 79 ∨ v 77 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : ¬ v 59 := u7x0 (d14861 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b43 : ¬ v 43 := u7x0 (d14860 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b51 : v 51 := u5x3 h.g37.c4798 b27 b132 b43 b59
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d15291 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 203 ∨ v 167 ∨ v 239 ∨ v 132 ∨ v 28 ∨ v 200 ∨ v 236 ∨ ¬ v 78 ∨ v 20 ∨ v 164 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inl z))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b204 : v 204 := u10x4 (d12972 v h) (neg2 b78) b28 b167 b239 b166 b238 b236 b164 b132
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d15292 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 88 ∨ v 10 ∨ v 167 ∨ v 126 ∨ v 165 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 110 ∨ v 33 ∨ v 18 ∨ v 27 ∨ v 41 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : v 265 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b82 : ¬ v 82 := u5x2 (d14874 v h) b33 (neg2 b83) b224 (neg2 b225)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  exact u5x5 h.g37.c4774 b27 b132 b168 b204 b59

theorem d15293 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 10 ∨ v 21 ∨ v 7 ∨ v 18 ∨ v 27 ∨ v 276 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u5x5 (d12747 v h) b276 b274 b7 (neg2 b261) b270

theorem d15294 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 160 ∨ v 33 ∨ v 20 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u10x0 (d15289 v h) b107 b160 b33 b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b74 : ¬ v 74 := u5x0 (d15233 v h) b109 b20 b111 b18
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b236 : ¬ v 236 := u3x0 h.g31.c3991 (neg2 b73) b20
  have b200 : ¬ v 200 := u3x0 h.g29.c3759 (neg2 b73) b20
  have b101 : ¬ v 101 := u3x0 h.g22.c3096 (neg2 b73) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b80 : v 80 := u7x0 (d15290 v h) (neg2 b8) b79 b77 b27 (neg2 b5) (neg2 b6)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b75 : ¬ v 75 := u11x0 (d15291 v h) b203 b167 b239 b132 b28 b200 b236 (neg2 b78) b20 b164
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b265 : v 265 := u7x0 (d15293 v h) b10 b21 b7 b18 b27 b276
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b88 : ¬ v 88 := u15x1 (d15292 v h) (neg2 b265) b10 b167 b126 b165 b7 (neg2 b8) (neg2 b110) b33 b18 b27 b41 (neg2 b6) (neg2 b225)
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b43 : v 43 := u3x2 h.g24.c3280 (neg2 b125) (neg2 b87)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b206 : ¬ v 206 := u3x0 h.g29.c3802 (neg2 b83) b37
  have b242 : ¬ v 242 := u3x0 h.g32.c4034 (neg2 b83) b37
  have b45 : v 45 := u3x2 h.g52.c7163 (neg2 b349) (neg2 b208)
  have b9 : v 9 := u7x0 (d13588 v h) b206 b242 b172 b241 b205 (neg2 b68)
  exact u4x4 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43) (neg2 b45)

theorem d15295 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 107 ∨ v 77 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  exact u7x7 (d15290 v h) b80 (neg2 b8) b79 b77 b27 (neg2 b5) (neg2 b6)

theorem d15296 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 220 ∨ ¬ v 75 ∨ v 20 ∨ v 77 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b78 : v 78 := u5x2 h.g13.c1441 b20 b77 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  exact u4x4 h.g30.c3888 (neg2 b220) b217 b218 b219

theorem d15297 (v : Nat → Prop) (h : Inputs v) : v 160 ∨ v 33 ∨ v 20 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : ¬ v 160 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b107 : v 107 := u9x0 (d15294 v h) b160 b33 b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b80 : v 80 := u6x0 (d15295 v h) (neg2 b107) b77 b27 (neg2 b5) (neg2 b6)
  have b16 : ¬ v 16 := u10x0 (d15296 v h) (neg2 b220) (neg2 b75) b20 b77 (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b8 : v 8 := u5x0 h.g11.c1203 b77 (neg2 b70) b79 b16
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b78 : ¬ v 78 := u11x8 (d15291 v h) (neg2 b75) b203 b167 b239 b132 b28 b200 b236 b20 b164
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b44 : v 44 := u5x0 h.g18.c2331 b77 b78 b79 (neg2 b88)
  have b59 : ¬ v 59 := u6x3 (d14898 v h) b79 b78 (neg2 b6) b77 (neg2 b5)
  have b35 : ¬ v 35 := u7x0 (d12455 v h) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5) b78
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b51 : v 51 := u5x3 h.g38.c4852 b27 b35 b43 b59
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b56 : ¬ v 56 := u4x3 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b51)
  exact u5x5 h.g20.c2657 b52 b77 b78 b79 b56

theorem d15298 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 68 ∨ ¬ v 160 ∨ v 123 ∨ v 20 ∨ v 77 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g26.c3503 (neg2 b160) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b74 : ¬ v 74 := u3x1 h.g26.c3502 (neg2 b160) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b107 : ¬ v 107 := u6x1 (d15295 v h) b80 b77 b27 (neg2 b5) (neg2 b6)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b82 : ¬ v 82 := u3x1 h.g26.c3504 (neg2 b160) b35
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b67 : ¬ v 67 := u3x1 h.g22.c3177 (neg2 b111) b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  have b51 : ¬ v 51 := u8x0 (d12459 v h) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77
  have b29 : ¬ v 29 := u4x1 h.g6.c542 (neg2 b26) (neg2 b42) (neg2 b45)
  have b90 : ¬ v 90 := u3x1 h.g26.c3505 (neg2 b160) b51
  have b32 : v 32 := u5x4 h.g15.c1739 b27 b29 b74 (neg2 b79)
  have b76 : v 76 := u5x4 h.g15.c1737 b27 b29 b74 (neg2 b79)
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u5x5 h.g44.c6253 b24 b127 b48 b199 b235

theorem d15299 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 222 ∨ v 114 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b223 : ¬ v 223 := u3x0 h.g30.c3906 (neg2 b67) b1
  have b116 : v 116 := u4x1 (d7748 v h) b1 b114 (neg2 b67)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g31.c3918 (neg2 b224) (neg2 b84) b33

theorem d15300 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 20 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b160 : v 160 := u8x0 (d15297 v h) b33 b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b74 : ¬ v 74 := u3x1 h.g26.c3502 (neg2 b160) b19
  have b78 : ¬ v 78 := u3x1 h.g26.c3503 (neg2 b160) b27
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b80 : v 80 := u13x0 (d15298 v h) b68 (neg2 b160) b123 b20 b77 (neg2 b26) (neg2 b3) b41 (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  have b29 : ¬ v 29 := u4x1 h.g6.c542 (neg2 b26) (neg2 b42) (neg2 b45)
  have b79 : ¬ v 79 := u5x3 h.g15.c1738 b27 b29 b74 (neg2 b80)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b35 : ¬ v 35 := u7x0 (d12455 v h) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5) b78
  have b95 : ¬ v 95 := u7x2 (d14921 v h) b78 b79 b111 b77 (neg2 b5) (neg2 b6)
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b82 : ¬ v 82 := u3x1 h.g26.c3504 (neg2 b160) b35
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b84 : ¬ v 84 := u3x1 h.g31.c3918 (neg2 b224) b33
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d15301 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 70 ∨ ¬ v 79 ∨ v 80 ∨ v 34 ∨ ¬ v 33 ∨ v 20 ∨ v 77 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u6x1 (d15295 v h) b80 b77 b27 (neg2 b5) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b74 : ¬ v 74 := u9x0 (d15072 v h) b20 b80 b77 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b22 : v 22 := u5x2 h.g13.c1460 b20 b77 b23 b80
  have b78 : v 78 := u5x2 h.g13.c1442 b20 b77 b23 b80
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b84 : ¬ v 84 := u6x0 (d11343 v h) b250 b214 b178 b13 b39
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b76 : ¬ v 76 := u6x0 (d15274 v h) b250 b214 b178 b23 b13
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b37 : v 37 := u5x1 h.g16.c1999 b35 b38 (neg2 b83) b76
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  exact u4x4 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33) (neg2 b37)

theorem d15302 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 123 ∨ v 124 ∨ v 74 ∨ v 36 ∨ v 7 ∨ v 28 ∨ ¬ v 79 ∨ v 20 ∨ v 18 ∨ v 27 ∨ ¬ v 3 ∨ v 164 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b29 : v 29 := u11x0 (d15280 v h) (neg2 b78) b74 b236 b200 b132 b28 (neg2 b79) b20 b27 b164
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b265 : v 265 := u7x0 (d15293 v h) b10 b21 b7 b18 b27 b276
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b266 : ¬ v 266 := u2x1 h.g56.c7511 (neg2 b265)
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b167 : v 167 := u13x2 (d15285 v h) (neg2 b78) b266 b74 b7 b28 (neg2 b79) b20 b27 (neg2 b3) b164 (neg2 b25) (neg2 b225)
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  exact u3x3 h.g26.c3553 (neg2 b167) (neg2 b84) b36

theorem d15303 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 79 ∨ v 80 ∨ v 20 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b107 : ¬ v 107 := u6x1 (d15295 v h) b80 b77 b27 (neg2 b5) (neg2 b6)
  have b33 : v 33 := u7x0 (d15300 v h) b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b101 : ¬ v 101 := u14x0 (d15279 v h) b166 (neg2 b8) b80 b107 b20 b77 b18 b27 (neg2 b3) b378 b41 (neg2 b5) (neg2 b6)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b78 : ¬ v 78 := u15x0 (d15302 v h) b123 b124 b74 b36 b7 b28 (neg2 b79) b20 b18 b27 (neg2 b3) b164 (neg2 b25) (neg2 b225)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  exact u4x4 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33) (neg2 b39)

theorem d15304 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 80 ∨ v 20 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b107 : ¬ v 107 := u6x1 (d15295 v h) b80 b77 b27 (neg2 b5) (neg2 b6)
  have b33 : v 33 := u7x0 (d15300 v h) b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b8 : ¬ v 8 := u9x0 (d15303 v h) (neg2 b79) b80 b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b74 : ¬ v 74 := u9x0 (d15072 v h) b20 b80 b77 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b70 : ¬ v 70 := u13x1 (d15301 v h) b8 (neg2 b79) b80 b34 (neg2 b33) b20 b77 (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  exact u2x2 h.g22.c3127 (neg2 b105) b73

theorem d15305 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 20 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : ¬ v 79 := u8x0 (d15304 v h) b80 b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b8 : ¬ v 8 := u7x1 (d15290 v h) b80 b79 b77 b27 (neg2 b5) (neg2 b6)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  exact u5x5 h.g11.c1210 b8 b77 b12 b79 b80

theorem d15306 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 79 ∨ ¬ v 80 ∨ v 34 ∨ ¬ v 26 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ v 159 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b74 : v 74 := u5x2 h.g14.c1684 b27 b73 (neg2 b79) (neg2 b80)
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b163 : v 163 := u11x1 (d15288 v h) (neg2 b101) (neg2 b80) (neg2 b79) b123 (neg2 b26) b27 b19 (neg2 b3) (neg2 b25) (neg2 b17)
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d15307 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 158 ∨ v 81 ∨ v 190 ∨ v 226 ∨ v 37 ∨ v 21 ∨ v 227 ∨ v 191 ∨ v 82 ∨ v 74 ∨ ¬ v 70 ∨ v 112 ∨ v 34 ∨ v 35 ∨ ¬ v 33 ∨ v 20 ∨ v 109 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b76 : v 76 := u5x4 h.g16.c1978 b35 b37 b74 b75
  have b84 : ¬ v 84 := u5x4 h.g16.c1979 b35 b37 b74 b75
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b22 : v 22 := u5x2 h.g12.c1428 b18 b21 b71 (neg2 b76)
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d15308 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 20 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u7x0 (d15305 v h) b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b33 : v 33 := u7x0 (d15300 v h) b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b101 : ¬ v 101 := u11x0 (d15306 v h) (neg2 b79) (neg2 b80) b34 (neg2 b26) b27 b19 (neg2 b3) b159 (neg2 b25) (neg2 b17)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b29 : v 29 := u5x1 h.g15.c1738 b27 b74 (neg2 b79) (neg2 b80)
  have b73 : v 73 := u5x1 h.g14.c1684 b27 b74 (neg2 b79) (neg2 b80)
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33)
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b7 : v 7 := u7x3 (d15293 v h) b265 b10 b21 b18 b27 b276
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b8 : v 8 := u21x0 (d15307 v h) b158 b81 b190 b226 b37 b21 b227 b191 b82 b74 (neg2 b70) b112 b34 b35 (neg2 b33) b20 b109 b18 (neg2 b3) (neg2 b17)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d15309 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  exact u2x2 h.g22.c3127 (neg2 b105) b73

theorem d15310 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 79 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 34 ∨ ¬ v 33 ∨ v 20 ∨ v 77 ∨ v 18 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ v 159 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b74 : ¬ v 74 := u5x0 (d15233 v h) b109 b20 b111 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b76 : ¬ v 76 := u3x1 h.g22.c3187 (neg2 b112) b20
  have b78 : v 78 := u5x2 h.g13.c1438 b20 b77 b79 b24
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u5x5 h.g35.c4501 b18 b34 b163 b199 b235

theorem d15311 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 7 ∨ v 28 ∨ v 155 ∨ v 111 ∨ ¬ v 80 ∨ v 34 ∨ v 35 ∨ ¬ v 33 ∨ v 20 ∨ v 109 ∨ v 18 ∨ v 27 ∨ ¬ v 3 ∨ v 164 ∨ v 154 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b74 : ¬ v 74 := u5x0 (d15233 v h) b109 b20 b111 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b75 : ¬ v 75 := u11x0 (d15291 v h) b203 b167 b239 b132 b28 b200 b236 (neg2 b78) b20 b164
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33)
  have b265 : v 265 := u7x0 (d15293 v h) b10 b21 b7 b18 b27 b276
  have b76 : v 76 := u5x4 h.g16.c1978 b35 b37 b74 b75
  have b84 : ¬ v 84 := u5x4 h.g16.c1979 b35 b37 b74 b75
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d15312 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b33 : v 33 := u7x0 (d15300 v h) b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b80 : v 80 := u7x0 (d15305 v h) b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b79 : ¬ v 79 := u7x0 (d15308 v h) b20 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b74 : ¬ v 74 := u5x0 (d15233 v h) b109 b20 b111 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b8 : v 8 := u16x0 (d15310 v h) b79 b198 b234 b162 b34 (neg2 b33) b20 b77 b18 b27 b19 (neg2 b3) b159 (neg2 b25) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b107 : v 107 := u18x0 (d15311 v h) b7 b28 b155 b111 (neg2 b80) b34 b35 (neg2 b33) b20 b109 b18 b27 (neg2 b3) b164 b154 (neg2 b25) (neg2 b225)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b78 : ¬ v 78 := u11x8 (d15291 v h) (neg2 b75) b203 b167 b239 b132 b28 b200 b236 b20 b164
  have b40 : v 40 := u5x4 h.g16.c2007 b36 b77 b78 b79
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  exact u4x4 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33) (neg2 b40)

theorem d15313 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 70 ∨ v 33 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u6x0 (d15312 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b71 : ¬ v 71 := u5x3 h.g11.c1204 b8 b77 (neg2 b70) b80
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u4x0 (d12746 v h) (neg2 b101) b109 b110
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b68 : ¬ v 68 := u4x0 (d13174 v h) b23 b13 (neg2 b74)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b72 : v 72 := u17x0 (d15225 v h) b68 (neg2 b20) b71 b124 b160 b78 (neg2 b106) b125 b161 b80 b123 b18 (neg2 b3) b41 (neg2 b5) (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b167 : ¬ v 167 := u3x0 h.g26.c3550 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  exact u28x28 (d15229 v h) b33 b203 b167 b131 b121 b157 (neg2 b7) b31 b23 (neg2 b14) b166 b130 b202 b200 b128 b118 b119 b155 b124 b160 (neg2 b106) b125 b161 b123 b27 (neg2 b5) (neg2 b6) (neg2 b225)

theorem d15314 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 195 ∨ v 231 ∨ v 101 ∨ v 31 ∨ v 23 ∨ ¬ v 14 ∨ v 155 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inl z))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b224 : ¬ v 224 := u11x0 (d15227 v h) b33 b23 b155 b124 b160 b125 b161 b123 b350 b41
  have b68 : ¬ v 68 := u6x0 (d15272 v h) b250 b214 b178 b13 b177
  have b76 : ¬ v 76 := u6x0 (d15274 v h) b250 b214 b178 b23 b13
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b116 : v 116 := u9x0 (d15276 v h) (neg2 b29) b68 b224 b101 b33 (neg2 b26) (neg2 b25) (neg2 b225)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b39 : v 39 := u6x5 (d11343 v h) (neg2 b84) b250 b214 b178 b13
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b156 : v 156 := u7x1 (d15213 v h) b88 b155 b160 b161 b18 b85
  have b35 : ¬ v 35 := u4x2 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b39)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b37 : v 37 := u5x1 h.g16.c1978 b35 b74 b75 b76
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  exact u5x5 h.g35.c4501 b18 b34 b163 b199 b235

theorem d15315 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 235 ∨ v 163 ∨ v 126 ∨ v 24 ∨ ¬ v 32 ∨ v 101 ∨ v 123 ∨ v 125 ∨ v 18 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b50 : v 50 := u5x3 h.g35.c4507 b18 b34 b163 b235
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b56 : ¬ v 56 := u4x3 h.g6.c573 (neg2 b26) (neg2 b32) (neg2 b50)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  exact u5x5 h.g44.c6241 b24 b127 b163 b56 b235

theorem d15316 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 160 ∨ v 231 ∨ v 101 ∨ v 123 ∨ ¬ v 79 ∨ ¬ v 26 ∨ v 27 ∨ v 19 ∨ v 159 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b32 : v 32 := u5x4 h.g15.c1739 b27 b29 b74 (neg2 b79)
  have b76 : v 76 := u5x4 h.g15.c1737 b27 b29 b74 (neg2 b79)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b34 : v 34 := u11x0 (d15315 v h) b235 b163 b126 b24 (neg2 b32) b101 b123 b125 b18 (neg2 b26)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  have b196 : v 196 := u9x5 (d11706 v h) b163 b24 (neg2 b32) b235 b197 b198 b40 (neg2 b25)
  have b56 : v 56 := u5x3 h.g44.c6295 b24 b40 b163 b235
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b50 : ¬ v 50 := u4x2 h.g6.c573 (neg2 b26) (neg2 b32) (neg2 b56)
  exact u3x3 (d12737 v h) b50 b101 (neg2 b90)

theorem d15317 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 124 ∨ v 10 ∨ v 21 ∨ v 200 ∨ v 51 ∨ v 35 ∨ v 129 ∨ v 201 ∨ v 81 ∨ v 130 ∨ v 202 ∨ v 125 ∨ v 27 ∨ v 276 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b92 : ¬ v 92 := u3x1 h.g26.c3521 (neg2 b162) b51
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b203 : ¬ v 203 := u2x0 h.g29.c3780 b92
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b267 : v 267 := u5x0 (d12977 v h) b271 b269 b265 b27
  exact u2x2 h.g56.c7514 (neg2 b266) (neg2 b267)

theorem d15318 (v : Nat → Prop) (h : Inputs v) : v 124 ∨ v 10 ∨ v 21 ∨ v 160 ∨ v 200 ∨ v 78 ∨ ¬ v 14 ∨ v 129 ∨ v 201 ∨ v 81 ∨ v 130 ∨ v 202 ∨ v 125 ∨ v 161 ∨ v 80 ∨ v 8 ∨ v 77 ∨ v 18 ∨ v 27 ∨ v 159 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 276 := by
  apply Classical.byContradiction
  intro rejected
  have b124 : ¬ v 124 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b162 : ¬ v 162 := u15x0 (d15317 v h) b124 b10 b21 b200 b51 b35 b129 b201 b81 b130 b202 b125 b27 b276
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u6x0 (d12257 v h) b266 b276 b273 b10 b21
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b92 : ¬ v 92 := u3x1 h.g24.c3289 (neg2 b126) b51
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b203 : ¬ v 203 := u2x0 h.g29.c3780 b92
  have b204 : v 204 := u9x2 (d15149 v h) b78 b27 (neg2 b14) b77 b168 b80 (neg2 b5) (neg2 b6)
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d15319 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 222 ∨ v 90 ∨ v 89 ∨ v 51 ∨ v 78 ∨ v 80 ∨ ¬ v 20 ∨ v 77 ∨ v 41 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b92 : ¬ v 92 := u3x1 h.g26.c3521 (neg2 b162) b51
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b52 : v 52 := u5x0 h.g20.c2658 b77 b78 (neg2 b91) b80
  have b49 : v 49 := u3x2 h.g30.c3912 (neg2 b223) (neg2 b91)
  exact u4x4 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49) (neg2 b52)

theorem d15320 (v : Nat → Prop) (h : Inputs v) : v 160 ∨ ¬ v 70 ∨ v 33 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : ¬ v 160 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b107 : ¬ v 107 := u6x1 (d15295 v h) b80 b77 b27 (neg2 b5) (neg2 b6)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b101 : ¬ v 101 := u10x0 (d15313 v h) (neg2 b70) b33 (neg2 b79) b80 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b20 : v 20 := u6x0 (d15312 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b78 : ¬ v 78 := u15x0 (d15314 v h) b195 b231 b101 b31 b23 (neg2 b14) b155 b33 (neg2 b79) (neg2 b26) b27 (neg2 b5) (neg2 b6) (neg2 b225)
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b89 : ¬ v 89 := u3x1 h.g22.c3133 (neg2 b105) b51
  have b200 : ¬ v 200 := u2x0 h.g29.c3756 b89
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b29 : v 29 := u12x0 (d15316 v h) b160 b231 b101 b123 (neg2 b79) (neg2 b26) b27 b19 b159 (neg2 b25) (neg2 b17)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b124 : v 124 := u23x0 (d15318 v h) b10 b21 b160 b200 b78 (neg2 b14) b129 b201 b81 b130 b202 b125 b161 b80 b8 b77 b18 b27 b159 (neg2 b5) (neg2 b6) b276
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b90 : ¬ v 90 := u3x1 h.g23.c3273 (neg2 b124) b51
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b162 : ¬ v 162 := u11x0 (d15319 v h) b222 b90 b89 b51 b78 b80 (neg2 b20) b77 b41 (neg2 b225)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u6x0 (d12257 v h) b266 b276 b273 b10 b21
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b235 : ¬ v 235 := u5x4 h.g38.c4833 b27 b35 b168 b51
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : ¬ v 208 := u5x3 h.g40.c5317 b21 b37 b163 b235
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d15321 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 33 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b107 : ¬ v 107 := u6x1 (d15295 v h) b80 b77 b27 (neg2 b5) (neg2 b6)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u6x0 (d15312 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b101 : ¬ v 101 := u10x0 (d15313 v h) (neg2 b70) b33 (neg2 b79) b80 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b78 : ¬ v 78 := u15x0 (d15314 v h) b195 b231 b101 b31 b23 (neg2 b14) b155 b33 (neg2 b79) (neg2 b26) b27 (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b160 : v 160 := u10x0 (d15320 v h) (neg2 b70) b33 (neg2 b79) b80 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b261 : ¬ v 261 := u13x0 (d15268 v h) (neg2 b7) (neg2 b42) b8 b18 b27 b378 b322 b350 b376 b348 b320 b85
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b59 : v 59 := u5x4 h.g38.c4834 b27 b35 b168 b51
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d15322 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u6x0 (d15312 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b70 : ¬ v 70 := u9x0 (d15321 v h) b33 (neg2 b79) b80 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b68 : ¬ v 68 := u4x0 (d13174 v h) b23 b13 (neg2 b74)
  have b72 : v 72 := u17x0 (d15225 v h) b68 (neg2 b20) b71 b124 b160 b78 (neg2 b106) b125 b161 b80 b123 b18 (neg2 b3) b41 (neg2 b5) (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b167 : ¬ v 167 := u3x0 h.g26.c3550 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  exact u28x28 (d15229 v h) b33 b203 b167 b131 b121 b157 (neg2 b7) b31 b23 (neg2 b14) b166 b130 b202 b200 b128 b118 b119 b155 b124 b160 (neg2 b106) b125 b161 b123 b27 (neg2 b5) (neg2 b6) (neg2 b225)

theorem d15323 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 36 ∨ ¬ v 33 ∨ v 80 ∨ v 8 ∨ v 77 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b83 : ¬ v 83 := u3x1 h.g22.c3180 (neg2 b111) b36
  have b78 : v 78 := u5x2 h.g16.c2011 b36 b77 b39 b80
  have b82 : ¬ v 82 := u5x2 h.g17.c2020 b36 b77 b39 b80
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : ¬ v 84 := u6x0 (d11343 v h) b250 b214 b178 b13 b39
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d15324 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 80 ∨ ¬ v 20 ∨ v 77 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b70 : ¬ v 70 := u10x0 (d15323 v h) b36 (neg2 b33) b80 b8 b77 (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  exact u4x4 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d15325 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u6x0 (d15312 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b33 : ¬ v 33 := u10x0 (d15324 v h) b80 (neg2 b20) b77 b18 (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b79 : ¬ v 79 := u8x1 (d15322 v h) b33 b80 (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b70 : ¬ v 70 := u5x2 h.g11.c1201 b8 b77 b79 b80
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b101 : v 101 := u2x0 (d12720 v h) b70
  exact u3x3 (d15309 v h) (neg2 b101) b106 b18

theorem d15326 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 132 ∨ ¬ v 70 ∨ v 166 ∨ v 238 ∨ v 202 ∨ v 203 ∨ v 167 ∨ v 239 ∨ v 8 ∨ ¬ v 20 ∨ v 164 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b236 : ¬ v 236 := u4x1 (d10932 v h) (neg2 b69) (neg2 b20) (neg2 b17)
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b204 : v 204 := u10x4 (d12969 v h) b8 (neg2 b70) b167 b239 b166 b238 b236 b164 b132
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d15327 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 128 ∨ ¬ v 79 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u6x0 (d15312 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b80 : v 80 := u6x0 (d15325 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b69 : ¬ v 69 := u13x0 (d15326 v h) b132 (neg2 b70) b166 b238 b202 b203 b167 b239 b8 (neg2 b20) b164 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b29 : v 29 := u5x1 h.g15.c1738 b27 b74 (neg2 b79) (neg2 b80)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b172 : ¬ v 172 := u7x2 (d15092 v h) (neg2 b29) b270 b269 (neg2 b3) (neg2 b25) (neg2 b17)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b267 : ¬ v 267 := u3x0 h.g45.c6483 (neg2 b208) b21
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b200 : v 200 := u5x1 h.g29.c3788 (neg2 b204) b201 b202 b203
  have b89 : v 89 := u2x1 h.g29.c3756 (neg2 b200)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b51 : v 51 := u3x2 h.g22.c3133 (neg2 b105) (neg2 b89)
  exact u4x4 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

theorem d15328 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 79 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b80 : v 80 := u6x0 (d15325 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b70 : ¬ v 70 := u8x0 (d15327 v h) b128 (neg2 b79) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b163 : v 163 := u11x1 (d15288 v h) (neg2 b101) (neg2 b80) (neg2 b79) b123 (neg2 b26) b27 b19 (neg2 b3) (neg2 b25) (neg2 b17)
  have b74 : v 74 := u5x2 h.g14.c1684 b27 b73 (neg2 b79) (neg2 b80)
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  exact u3x3 h.g26.c3502 (neg2 b160) (neg2 b74) b19

theorem d15329 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : v 80 := u6x0 (d15325 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b81 : v 81 := u7x0 (d15328 v h) (neg2 b79) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b105 : ¬ v 105 := u3x0 h.g22.c3131 (neg2 b81) b35
  have b101 : ¬ v 101 := u11x0 (d15306 v h) (neg2 b79) (neg2 b80) b34 (neg2 b26) b27 b19 (neg2 b3) b159 (neg2 b25) (neg2 b17)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  exact u2x2 h.g22.c3135 (neg2 b106) b74

theorem d15330 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 111 ∨ v 109 ∨ v 18 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  exact u2x2 h.g22.c3168 (neg2 b110) b78

theorem d15331 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 183 ∨ v 219 ∨ v 255 ∨ v 253 ∨ v 217 ∨ v 148 ∨ v 32 ∨ v 181 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b181 : ¬ v 181 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d15332 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 33 ∨ v 115 ∨ v 223 ∨ v 41 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  exact u3x3 h.g30.c3902 (neg2 b222) (neg2 b82) b33

theorem d15333 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 7 ∨ v 161 ∨ v 156 ∨ v 155 ∨ v 101 ∨ v 8 ∨ v 18 ∨ v 27 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b160 : v 160 := u7x3 (d15213 v h) b88 b156 b155 b161 b18 b85
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u13x13 (d15268 v h) (neg2 b261) (neg2 b7) (neg2 b42) b8 b18 b27 b378 b322 b350 b376 b348 b320 b85

theorem d15334 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b77 : ¬ v 77 := u6x0 (d15269 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b20 : v 20 := u6x0 (d15312 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b79 : ¬ v 79 := u6x0 (d15329 v h) (neg2 b26) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u5x0 (d15330 v h) b111 b109 b18 b27
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b78 : ¬ v 78 := u9x0 (d15331 v h) b183 b219 b255 b253 b217 b148 b32 b181
  have b35 : ¬ v 35 := u7x0 (d12455 v h) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5) b78
  have b95 : ¬ v 95 := u7x2 (d14921 v h) b78 b79 b111 b77 (neg2 b5) (neg2 b6)
  have b7 : v 7 := u5x0 h.g10.c950 b77 b78 b79 b15
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b88 : v 88 := u16x0 (d15333 v h) (neg2 b7) b161 b156 b155 b101 b8 b18 b27 b378 b322 b350 b376 b348 b320 b85
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b33 : v 33 := u6x1 (d15332 v h) (neg2 b88) b115 b223 b41 (neg2 b225)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b33)
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  exact u5x5 h.g17.c2016 b36 b77 (neg2 b82) b79 b40

theorem d15335 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 166 ∨ v 18 ∨ v 80 ∨ v 77 ∨ ¬ v 101 ∨ v 107 ∨ ¬ v 3 ∨ v 378 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b8 : v 8 := u9x4 (d15072 v h) (neg2 b74) b20 b80 b77 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  exact u14x14 (d15279 v h) (neg2 b101) b166 (neg2 b8) b80 b107 b20 b77 b18 b27 (neg2 b3) b378 b41 (neg2 b5) (neg2 b6)

theorem d15336 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 70 ∨ ¬ v 101 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b80 : ¬ v 80 := u7x6 (d14913 v h) (neg2 b79) b155 b119 b154 b118 b26
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b20 : v 20 := u14x0 (d15335 v h) b166 b18 b80 b77 (neg2 b101) b107 (neg2 b3) b378 b41 (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b14 : v 14 := u5x3 h.g11.c1234 b8 (neg2 b69) (neg2 b70) b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b7 : ¬ v 7 := u8x1 (d12259 v h) (neg2 b59) (neg2 b5) (neg2 b14) b77 b80 (neg2 b6) (neg2 b94)
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d15337 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 20 ∨ v 80 ∨ ¬ v 70 ∨ v 109 ∨ v 77 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b74 : ¬ v 74 := u9x0 (d15072 v h) b20 b80 b77 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b106 : v 106 := u4x0 (d12746 v h) (neg2 b101) b109 b110
  exact u2x2 h.g22.c3135 (neg2 b106) b74

theorem d15339 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 74 ∨ ¬ v 78 ∨ v 7 ∨ v 28 ∨ v 20 ∨ v 155 ∨ v 156 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 3 ∨ v 164 ∨ v 159 ∨ v 154 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b265 : v 265 := u8x2 (d11105 v h) b88 b155 b156 b161 b160 b159 b154
  have b266 : v 266 := u13x1 (d15285 v h) (neg2 b78) b167 b74 b7 b28 (neg2 b79) b20 b27 (neg2 b3) b164 (neg2 b25) (neg2 b225)
  exact u2x2 h.g56.c7511 (neg2 b265) (neg2 b266)

theorem d15340 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 88 ∨ v 237 ∨ v 236 ∨ v 132 ∨ v 238 ∨ ¬ v 2 ∨ v 26 ∨ v 27 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b43 : v 43 := u5x2 h.g37.c4790 b27 b132 b204 b240
  have b42 : v 42 := u5x2 h.g36.c4546 b26 b132 b204 b240
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d15341 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 78 ∨ v 166 ∨ v 238 ∨ v 202 ∨ v 7 ∨ v 28 ∨ v 164 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b239 : ¬ v 239 := u3x0 h.g32.c4013 (neg2 b68) b7
  have b167 : ¬ v 167 := u3x0 h.g26.c3549 (neg2 b68) b7
  have b203 : ¬ v 203 := u3x0 h.g29.c3781 (neg2 b68) b7
  have b204 : v 204 := u10x4 (d12972 v h) (neg2 b78) b28 b167 b239 b166 b238 b236 b164 b132
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d15342 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 8 ∨ v 20 ∨ v 155 ∨ ¬ v 101 ∨ v 123 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b74 : ¬ v 74 := u7x1 (d15081 v h) (neg2 b78) b20 b109 b27 (neg2 b25) (neg2 b17)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b29 : v 29 := u11x0 (d15280 v h) (neg2 b78) b74 b236 b200 b132 b28 (neg2 b79) b20 b27 b164
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b88 : v 88 := u16x0 (d15339 v h) b74 (neg2 b78) b7 b28 b20 b155 b156 (neg2 b79) b27 (neg2 b3) b164 b159 b154 (neg2 b25) (neg2 b225)
  have b44 : v 44 := u17x0 (d15340 v h) (neg2 b88) b237 b236 b132 b238 (neg2 b2) b26 b27 b378 b322 b350 b376 b348 b320 b85 (neg2 b5)
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b172 : ¬ v 172 := u5x2 h.g40.c5269 b21 b127 b199 b235
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  exact u3x3 h.g46.c6549 (neg2 b275) (neg2 b204) b7

theorem d15343 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 18 ∨ v 80 ∨ ¬ v 70 ∨ ¬ v 101 ∨ v 123 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : v 8 := u11x0 (d15337 v h) b20 b80 (neg2 b70) b109 b77 (neg2 b101) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b78 : ¬ v 78 := u11x0 (d15342 v h) (neg2 b8) b20 b155 (neg2 b101) b123 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d15344 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 101 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b80 : ¬ v 80 := u7x6 (d14913 v h) (neg2 b79) b155 b119 b154 b118 b26
  have b18 : v 18 := u9x0 (d15336 v h) (neg2 b70) (neg2 b101) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u11x0 (d15343 v h) (neg2 b18) b80 (neg2 b70) (neg2 b101) b123 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b14 : v 14 := u5x3 h.g11.c1234 b8 (neg2 b69) (neg2 b70) b80
  have b106 : v 106 := u4x0 (d12746 v h) (neg2 b101) b109 b110
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d15345 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 28 ∨ ¬ v 36 ∨ ¬ v 82 ∨ ¬ v 88 ∨ ¬ v 7 ∨ v 231 ∨ ¬ v 78 ∨ v 74 ∨ v 236 ∨ v 200 ∨ v 20 ∨ ¬ v 2 ∨ v 33 ∨ ¬ v 79 ∨ v 26 ∨ v 27 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b149 : ¬ v 149 := u1x0 (d14333 v h) 
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b87 : ¬ v 87 := u3x1 h.g30.c3911 (neg2 b223) b41
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b83 : ¬ v 83 := u5x1 (d14874 v h) b33 (neg2 b82) b224 (neg2 b225)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b86 : ¬ v 86 := u3x1 h.g23.c3206 (neg2 b114) b41
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b358 : ¬ v 358 := u2x0 h.g53.c7233 b184
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b150 : ¬ v 150 := u3x0 h.g25.c3438 (neg2 b82) b33
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b29 : v 29 := u11x0 (d15280 v h) (neg2 b78) b74 b236 b200 b132 b28 (neg2 b79) b20 b27 b164
  have b44 : v 44 := u17x0 (d15340 v h) (neg2 b88) b237 b236 b132 b238 (neg2 b2) b26 b27 b378 b322 b350 b376 b348 b320 b85 (neg2 b5)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b9 : ¬ v 9 := u4x1 h.g1.c131 (neg2 b7) (neg2 b44) (neg2 b45)
  have b37 : ¬ v 37 := u4x1 h.g7.c635 (neg2 b36) (neg2 b44) (neg2 b45)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b68 : v 68 := u5x4 h.g15.c1825 b33 b37 (neg2 b82) b67
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b152 : ¬ v 152 := u3x0 h.g25.c3450 (neg2 b68) b1
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b172 : ¬ v 172 := u5x2 h.g41.c5323 b21 b37 b199 b235
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b208 : ¬ v 208 := u3x1 h.g53.c7246 (neg2 b359) b9
  have b244 : ¬ v 244 := u5x4 h.g39.c5153 b9 b37 b153 b189
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d15346 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 36 ∨ ¬ v 82 ∨ ¬ v 88 ∨ ¬ v 7 ∨ v 231 ∨ ¬ v 78 ∨ v 74 ∨ v 236 ∨ v 200 ∨ v 8 ∨ v 20 ∨ ¬ v 2 ∨ v 33 ∨ ¬ v 79 ∨ v 26 ∨ v 27 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b83 : ¬ v 83 := u5x1 (d14874 v h) b33 (neg2 b82) b224 (neg2 b225)
  have b130 : ¬ v 130 := u2x0 h.g24.c3308 b83
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b132 : v 132 := u21x0 (d15345 v h) b28 (neg2 b36) (neg2 b82) (neg2 b88) (neg2 b7) b231 (neg2 b78) b74 b236 b200 b20 (neg2 b2) b33 (neg2 b79) b26 b27 b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b131 : v 131 := u5x4 h.g24.c3324 (neg2 b132) b128 b129 b130
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b84 : v 84 := u2x1 h.g24.c3316 (neg2 b131)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  exact u3x3 h.g26.c3487 (neg2 b157) (neg2 b84) b34

theorem d15347 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 195 ∨ v 231 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 123 ∨ v 233 ∨ v 125 ∨ v 197 ∨ v 161 ∨ v 19 ∨ v 159 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inl z))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d15348 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 88 ∨ ¬ v 7 ∨ v 76 ∨ v 231 ∨ ¬ v 110 ∨ v 74 ∨ v 236 ∨ v 200 ∨ v 8 ∨ v 20 ∨ ¬ v 2 ∨ v 33 ∨ ¬ v 79 ∨ v 26 ∨ v 27 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b36 : v 36 := u3x2 h.g22.c3172 (neg2 b110) (neg2 b82)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b28 : v 28 := u21x0 (d15346 v h) (neg2 b36) (neg2 b82) (neg2 b88) (neg2 b7) b231 (neg2 b78) b74 b236 b200 b8 b20 (neg2 b2) b33 (neg2 b79) b26 b27 b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b87 : ¬ v 87 := u3x1 h.g30.c3911 (neg2 b223) b41
  have b37 : ¬ v 37 := u4x3 h.g6.c523 (neg2 b28) (neg2 b29) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g0.c75 (neg2 b7) (neg2 b28) (neg2 b29)
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b241 : ¬ v 241 := u3x0 h.g32.c4026 (neg2 b82) b37
  have b169 : ¬ v 169 := u3x0 h.g26.c3562 (neg2 b82) b37
  have b205 : ¬ v 205 := u3x0 h.g29.c3794 (neg2 b82) b37
  have b68 : v 68 := u5x4 h.g15.c1825 b33 b37 (neg2 b82) b67
  have b75 : v 75 := u5x3 h.g16.c1987 b35 b37 (neg2 b82) b76
  have b171 : ¬ v 171 := u3x0 h.g27.c3574 (neg2 b68) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b172 : ¬ v 172 := u4x0 h.g27.c3581 b169 b170 b171
  exact u7x7 (d13588 v h) b9 b206 b242 b172 b241 b205 (neg2 b68)

theorem d15349 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 28 ∨ v 178 ∨ ¬ v 45 ∨ ¬ v 94 ∨ v 174 ∨ ¬ v 83 ∨ v 129 ∨ ¬ v 88 ∨ ¬ v 7 ∨ v 10 ∨ v 80 ∨ v 8 ∨ v 20 ∨ ¬ v 101 ∨ v 128 ∨ ¬ v 79 ∨ v 26 ∨ ¬ v 3 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b74 : ¬ v 74 := u9x0 (d15072 v h) b20 b80 b77 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b110 : v 110 := u4x3 (d12746 v h) b106 (neg2 b101) b109
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  have b236 : ¬ v 236 := u3x0 h.g31.c3990 (neg2 b69) b8
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b38 : v 38 := u5x2 h.g17.c2026 b36 b77 (neg2 b83) b80
  have b12 : ¬ v 12 := u4x1 h.g3.c268 (neg2 b6) (neg2 b35) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b14 : v 14 := u5x3 h.g11.c1216 b8 b77 b12 b80
  have b71 : ¬ v 71 := u5x3 h.g12.c1267 b8 b10 b12 b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b39 : ¬ v 39 := u4x3 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35)
  have b22 : v 22 := u5x2 h.g13.c1460 b20 b77 b23 b80
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b84 : ¬ v 84 := u6x0 (d11343 v h) b250 b214 b178 b13 b39
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  have b72 : ¬ v 72 := u6x4 (d13553 v h) b12 b174 b246 b210 b11
  have b44 : v 44 := u17x0 (d15340 v h) (neg2 b88) b237 b236 b132 b238 (neg2 b2) b26 b27 b378 b322 b350 b376 b348 b320 b85 (neg2 b5)
  have b61 : v 61 := u5x1 h.g20.c2881 b58 (neg2 b94) b71 b72
  exact u4x4 h.g8.c747 (neg2 b44) (neg2 b45) (neg2 b60) (neg2 b61)

theorem d15350 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 37 ∨ v 35 ∨ v 28 ∨ v 245 ∨ v 58 ∨ v 59 ∨ ¬ v 45 ∨ ¬ v 94 ∨ ¬ v 377 ∨ ¬ v 88 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 137 ∨ ¬ v 79 ∨ v 26 ∨ v 27 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b30 : ¬ v 30 := u4x1 h.g6.c527 (neg2 b29) (neg2 b37) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3371 (neg2 b88) b46
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  have b212 : ¬ v 212 := u3x1 h.g55.c7396 (neg2 b377) b46
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b314 : v 314 := u5x2 h.g49.c6892 (neg2 b78) b313 b315 b316
  have b158 : ¬ v 158 := u3x1 h.g50.c6978 (neg2 b327) b58
  have b168 : ¬ v 168 := u3x1 h.g49.c6872 (neg2 b314) b28
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b51 : v 51 := u5x3 h.g38.c4834 b27 b35 b168 b59
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  exact u5x5 h.g36.c4563 b26 (neg2 b122) b168 b50 b58

theorem d15351 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 178 ∨ ¬ v 45 ∨ ¬ v 94 ∨ v 174 ∨ ¬ v 83 ∨ v 129 ∨ ¬ v 88 ∨ ¬ v 7 ∨ v 80 ∨ v 8 ∨ v 20 ∨ ¬ v 101 ∨ v 81 ∨ ¬ v 79 ∨ v 26 ∨ ¬ v 3 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b74 : ¬ v 74 := u9x0 (d15072 v h) b20 b80 b77 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b110 : v 110 := u4x3 (d12746 v h) b106 (neg2 b101) b109
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b59 : ¬ v 59 := u4x2 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b60)
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b236 : ¬ v 236 := u3x0 h.g31.c3990 (neg2 b69) b8
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b35 : ¬ v 35 := u30x0 (d15349 v h) b28 b178 (neg2 b45) (neg2 b94) b174 (neg2 b83) b129 (neg2 b88) (neg2 b7) b10 b80 b8 b20 (neg2 b101) b128 (neg2 b79) b26 (neg2 b3) b378 b322 b350 b376 b348 b320 b85 (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b37 : v 37 := u5x1 h.g16.c1981 b35 b74 (neg2 b83) b76
  have b38 : ¬ v 38 := u19x0 (d15350 v h) (neg2 b37) b35 b28 b245 b58 b59 (neg2 b45) (neg2 b94) (neg2 b377) (neg2 b88) (neg2 b29) (neg2 b78) (neg2 b2) b137 (neg2 b79) b26 b27 (neg2 b5)
  have b36 : v 36 := u5x0 h.g17.c2026 b77 b38 (neg2 b83) b80
  have b44 : ¬ v 44 := u4x2 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b45)
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  have b132 : v 132 := u17x4 (d15340 v h) b44 (neg2 b88) b237 b236 b238 (neg2 b2) b26 b27 b378 b322 b350 b376 b348 b320 b85 (neg2 b5)
  exact u5x5 h.g24.c3324 (neg2 b132) b128 b129 b130 b131

theorem d15352 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 7 ∨ v 80 ∨ v 8 ∨ v 20 ∨ ¬ v 101 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b74 : ¬ v 74 := u9x0 (d15072 v h) b20 b80 b77 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b110 : v 110 := u4x3 (d12746 v h) b106 (neg2 b101) b109
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b236 : ¬ v 236 := u3x0 h.g31.c3990 (neg2 b69) b8
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b82 : ¬ v 82 := u20x0 (d15348 v h) (neg2 b88) (neg2 b7) b76 b231 (neg2 b110) b74 b236 b200 b8 b20 (neg2 b2) b33 (neg2 b79) b26 b27 b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b86 : ¬ v 86 := u3x1 h.g30.c3903 (neg2 b222) b41
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b59 : ¬ v 59 := u4x2 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b60)
  have b28 : v 28 := u28x0 (d15351 v h) b178 (neg2 b45) (neg2 b94) b174 (neg2 b83) b129 (neg2 b88) (neg2 b7) b80 b8 b20 (neg2 b101) b81 (neg2 b79) b26 (neg2 b3) b378 b322 b350 b376 b348 b320 b85 (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b61 : ¬ v 61 := u4x3 h.g7.c607 (neg2 b28) (neg2 b29) (neg2 b60)
  have b57 : ¬ v 57 := u4x2 h.g7.c591 (neg2 b25) (neg2 b28) (neg2 b60)
  have b63 : v 63 := u5x3 h.g21.c2959 b59 b61 b74 b76
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b13 : ¬ v 13 := u4x1 h.g2.c189 (neg2 b7) (neg2 b60) (neg2 b63)
  have b31 : ¬ v 31 := u4x1 h.g7.c609 (neg2 b28) (neg2 b60) (neg2 b63)
  have b251 : ¬ v 251 := u3x0 h.g32.c4088 (neg2 b68) b13
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  have b215 : ¬ v 215 := u3x0 h.g30.c3856 (neg2 b68) b13
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d15354 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 168 ∨ v 167 ∨ ¬ v 78 ∨ ¬ v 79 ∨ v 164 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  exact u5x5 h.g26.c3556 (neg2 b168) b164 b165 b166 b167

theorem d15355 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 374 ∨ v 36 ∨ ¬ v 168 ∨ ¬ v 84 ∨ v 227 ∨ v 8 ∨ v 226 ∨ v 228 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u3x1 h.g55.c7367 (neg2 b374) b34
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g39.c4998 b8 b36 (neg2 b168) b194 b230

theorem d15356 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 168 ∨ ¬ v 84 ∨ v 163 ∨ v 231 ∨ v 227 ∨ v 8 ∨ v 20 ∨ v 226 ∨ ¬ v 2 ∨ v 33 ∨ v 233 ∨ v 228 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b34 : v 34 := u9x0 (d15355 v h) (neg2 b374) b36 (neg2 b168) (neg2 b84) b227 b8 b226 b228
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b199 : ¬ v 199 := u7x0 (d14598 v h) b317 b345 b373 b35 b33 (neg2 b225)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u5x5 h.g39.c5070 b20 b36 b163 b199 b235

theorem d15357 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 80 ∨ v 8 ∨ v 20 ∨ ¬ v 101 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b74 : ¬ v 74 := u9x0 (d15072 v h) b20 b80 b77 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b110 : v 110 := u4x3 (d12746 v h) b106 (neg2 b101) b109
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b88 : ¬ v 88 := u12x0 (d15352 v h) (neg2 b7) b80 b8 b20 (neg2 b101) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b265 : v 265 := u8x2 (d11105 v h) b88 b155 b156 b161 b160 b159 b154
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b266 : ¬ v 266 := u2x1 h.g56.c7511 (neg2 b265)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b28 : v 28 := u6x0 (d15354 v h) (neg2 b168) b167 (neg2 b78) (neg2 b79) b164
  have b36 : v 36 := u15x0 (d15356 v h) (neg2 b168) (neg2 b84) b163 b231 b227 b8 b20 b226 (neg2 b2) b33 b233 b228 (neg2 b5) (neg2 b225)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g6.c523 (neg2 b28) (neg2 b29) (neg2 b36)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u5x5 h.g40.c5314 b21 b37 b163 b199 b235

theorem d15358 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 44 ∨ v 68 ∨ ¬ v 88 ∨ v 7 ∨ ¬ v 29 ∨ v 224 ∨ ¬ v 110 ∨ ¬ v 18 ∨ v 80 ∨ v 77 ∨ v 33 ∨ ¬ v 79 ∨ v 41 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b38 : v 38 := u5x2 h.g17.c2026 b36 b77 (neg2 b83) b80
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b30 : ¬ v 30 := u4x1 h.g6.c527 (neg2 b29) (neg2 b37) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3371 (neg2 b88) b46
  have b212 : ¬ v 212 := u3x1 h.g55.c7396 (neg2 b377) b46
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b61 : ¬ v 61 := u4x3 h.g8.c747 (neg2 b44) (neg2 b45) (neg2 b60)
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  have b172 : ¬ v 172 := u3x1 h.g50.c6981 (neg2 b327) b61
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b270 : ¬ v 270 := u3x0 h.g45.c6509 (neg2 b176) b30
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b158 : ¬ v 158 := u3x1 h.g50.c6978 (neg2 b327) b58
  have b261 : ¬ v 261 := u5x3 (d12747 v h) b276 b274 b7 b270
  exact u2x2 (d12718 v h) b261 b158

theorem d15359 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 36 ∨ ¬ v 44 ∨ v 68 ∨ ¬ v 88 ∨ v 66 ∨ v 224 ∨ v 33 ∨ v 41 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b37 : v 37 := u5x1 h.g15.c1825 b33 (neg2 b82) b67 b68
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  exact u4x4 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44) (neg2 b45)

theorem d15360 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 88 ∨ v 7 ∨ ¬ v 29 ∨ ¬ v 110 ∨ ¬ v 18 ∨ v 80 ∨ v 236 ∨ ¬ v 101 ∨ v 33 ∨ ¬ v 79 ∨ v 26 ∨ v 27 ∨ v 41 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b68 : ¬ v 68 := u8x0 (d15341 v h) (neg2 b78) b166 b238 b202 b7 b28 b164
  have b44 : v 44 := u17x0 (d15340 v h) (neg2 b88) b237 b236 b132 b238 (neg2 b2) b26 b27 b378 b322 b350 b376 b348 b320 b85 (neg2 b5)
  have b36 : v 36 := u15x0 (d15358 v h) (neg2 b44) b68 (neg2 b88) b7 (neg2 b29) b224 (neg2 b110) (neg2 b18) b80 b77 b33 (neg2 b79) b41 (neg2 b225)
  have b82 : ¬ v 82 := u10x0 (d15359 v h) (neg2 b36) (neg2 b44) b68 (neg2 b88) b66 b224 b33 b41 (neg2 b225)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  exact u4x4 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44) (neg2 b45)

theorem d15361 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 28 ∨ ¬ v 88 ∨ v 7 ∨ ¬ v 29 ∨ ¬ v 110 ∨ ¬ v 2 ∨ v 26 ∨ v 27 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 189 ∨ v 41 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b44 : ¬ v 44 := u4x2 h.g6.c551 (neg2 b28) (neg2 b29) (neg2 b45)
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b240 : ¬ v 240 := u5x4 h.g38.c4927 b7 b36 b44 b189
  have b43 : v 43 := u5x2 h.g37.c4790 b27 b132 b204 b240
  have b42 : v 42 := u5x2 h.g36.c4546 b26 b132 b204 b240
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d15362 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 220 ∨ ¬ v 78 ∨ v 217 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  exact u4x4 h.g30.c3888 (neg2 b220) b217 b218 b219

theorem d15363 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 7 ∨ ¬ v 29 ∨ ¬ v 110 ∨ ¬ v 18 ∨ v 80 ∨ v 236 ∨ v 217 ∨ ¬ v 101 ∨ v 33 ∨ ¬ v 79 ∨ v 26 ∨ v 27 ∨ v 41 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b28 : v 28 := u16x0 (d15360 v h) (neg2 b88) b7 (neg2 b29) (neg2 b110) (neg2 b18) b80 b236 (neg2 b101) b33 (neg2 b79) b26 b27 b41 (neg2 b5) (neg2 b225)
  have b36 : v 36 := u15x0 (d15361 v h) (neg2 b28) (neg2 b88) b7 (neg2 b29) (neg2 b110) (neg2 b2) b26 b27 b378 b322 b350 b189 b41 (neg2 b5)
  have b37 : ¬ v 37 := u4x3 h.g6.c523 (neg2 b28) (neg2 b29) (neg2 b36)
  have b32 : v 32 := u5x0 (d15362 v h) (neg2 b220) (neg2 b78) b217 (neg2 b79)
  have b40 : ¬ v 40 := u4x3 h.g6.c526 (neg2 b28) (neg2 b32) (neg2 b36)
  have b83 : ¬ v 83 := u5x3 h.g15.c1821 b33 b37 b66 b40
  have b67 : v 67 := u5x3 h.g15.c1818 b33 b37 b66 b40
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b223 : ¬ v 223 := u3x0 h.g30.c3906 (neg2 b67) b1
  exact u6x6 (d15332 v h) (neg2 b88) b33 b115 b223 b41 (neg2 b225)

theorem d15364 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 8 ∨ v 20 ∨ ¬ v 101 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b236 : ¬ v 236 := u3x0 h.g31.c3990 (neg2 b69) b8
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b217 : ¬ v 217 := u4x0 (d10790 v h) (neg2 b6) (neg2 b69) (neg2 b5)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b74 : ¬ v 74 := u9x0 (d15072 v h) b20 b80 b77 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b18 : v 18 := u3x2 (d15309 v h) (neg2 b101) b106
  have b110 : v 110 := u4x3 (d12746 v h) b106 (neg2 b101) b109
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b7 : ¬ v 7 := u11x0 (d15357 v h) b80 b8 b20 (neg2 b101) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b88 : ¬ v 88 := u16x0 (d15363 v h) b7 (neg2 b29) (neg2 b110) (neg2 b18) b80 b236 b217 (neg2 b101) b33 (neg2 b79) b26 b27 b41 (neg2 b5) (neg2 b225)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b265 : v 265 := u8x2 (d11105 v h) b88 b155 b156 b161 b160 b159 b154
  have b28 : v 28 := u16x4 (d15339 v h) b88 b74 (neg2 b78) b7 b20 b155 b156 (neg2 b79) b27 (neg2 b3) b164 b159 b154 (neg2 b25) (neg2 b225)
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b266 : ¬ v 266 := u2x1 h.g56.c7511 (neg2 b265)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b36 : v 36 := u15x0 (d15356 v h) (neg2 b168) (neg2 b84) b163 b231 b227 b8 b20 b226 (neg2 b2) b33 b233 b228 (neg2 b5) (neg2 b225)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b37 : ¬ v 37 := u4x3 h.g6.c523 (neg2 b28) (neg2 b29) (neg2 b36)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b235 : v 235 := u5x4 h.g40.c5317 b21 b37 b163 (neg2 b208)
  have b230 : v 230 := u5x4 h.g40.c5236 b10 b37 b158 (neg2 b208)
  have b43 : v 43 := u5x2 h.g37.c4791 b27 b132 b204 (neg2 b235)
  have b42 : v 42 := u5x2 h.g36.c4547 b26 b132 b204 (neg2 b230)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d15365 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ v 118 ∨ ¬ v 79 ∨ v 26 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b119 : ¬ v 119 := u3x0 h.g23.c3238 (neg2 b78) b26
  exact u8x8 (d12277 v h) (neg2 b80) b120 b156 b119 b155 b154 b26 b118

theorem d15366 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 70 ∨ v 109 ∨ ¬ v 101 ∨ v 81 ∨ ¬ v 79 ∨ v 26 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ v 159 ∨ v 154 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b29 : v 29 := u5x1 h.g14.c1657 b26 b70 (neg2 b79) (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b78 : ¬ v 78 := u6x0 (d15365 v h) (neg2 b80) b118 (neg2 b79) b26 b154
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b106 : v 106 := u4x0 (d12746 v h) (neg2 b101) b109 b110
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  exact u6x6 (d12257 v h) b265 b266 b276 b273 b10 b21

theorem d15367 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 8 ∨ v 20 ∨ ¬ v 101 ∨ v 123 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  exact u11x11 (d15342 v h) (neg2 b78) (neg2 b8) b20 b155 (neg2 b101) b123 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)

theorem d15368 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 101 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b70 : ¬ v 70 := u8x0 (d15344 v h) (neg2 b101) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : ¬ v 80 := u14x0 (d15366 v h) b70 b109 (neg2 b101) b81 (neg2 b79) b26 b27 b19 (neg2 b3) b159 b154 (neg2 b25) (neg2 b225)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b8 : v 8 := u10x1 (d15364 v h) b80 b20 (neg2 b101) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b18 : v 18 := u14x2 (d15335 v h) b20 b166 b80 b77 (neg2 b101) b107 (neg2 b3) b378 b41 (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b78 : ¬ v 78 := u10x0 (d15367 v h) (neg2 b8) b20 (neg2 b101) b123 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d15369 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 28 ∨ ¬ v 20 ∨ v 80 ∨ v 109 ∨ ¬ v 101 ∨ v 33 ∨ ¬ v 79 ∨ v 26 ∨ v 27 ∨ v 19 ∨ v 41 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b236 : ¬ v 236 := u4x1 (d10932 v h) (neg2 b69) (neg2 b20) (neg2 b17)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b18 : v 18 := u3x2 (d15309 v h) (neg2 b101) b106
  have b110 : v 110 := u4x3 (d12746 v h) b106 (neg2 b101) b109
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b88 : ¬ v 88 := u16x1 (d15360 v h) b28 b7 (neg2 b29) (neg2 b110) (neg2 b18) b80 b236 (neg2 b101) b33 (neg2 b79) b26 b27 b41 (neg2 b5) (neg2 b225)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b265 : v 265 := u8x2 (d11105 v h) b88 b155 b156 b161 b160 b159 b154
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b168 : ¬ v 168 := u6x1 (d15354 v h) b28 b167 (neg2 b78) (neg2 b79) b164
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b266 : ¬ v 266 := u2x1 h.g56.c7511 (neg2 b265)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d15370 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b70 : ¬ v 70 := u8x0 (d15344 v h) (neg2 b101) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : ¬ v 80 := u14x0 (d15366 v h) b70 b109 (neg2 b101) b81 (neg2 b79) b26 b27 b19 (neg2 b3) b159 b154 (neg2 b25) (neg2 b225)
  have b20 : v 20 := u8x0 (d15368 v h) (neg2 b101) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b78 : ¬ v 78 := u14x0 (d15369 v h) b28 (neg2 b20) b80 b109 (neg2 b101) b33 (neg2 b79) b26 b27 b19 b41 (neg2 b5) (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b106 : v 106 := u4x0 (d12746 v h) (neg2 b101) b109 b110
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b68 : ¬ v 68 := u4x0 (d13174 v h) b23 b13 (neg2 b74)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b72 : v 72 := u17x0 (d15225 v h) b68 (neg2 b20) b71 b124 b160 b78 (neg2 b106) b125 b161 b80 b123 b18 (neg2 b3) b41 (neg2 b5) (neg2 b225)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b167 : ¬ v 167 := u3x0 h.g26.c3550 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  exact u28x28 (d15229 v h) b33 b203 b167 b131 b121 b157 (neg2 b7) b31 b23 (neg2 b14) b166 b130 b202 b200 b128 b118 b119 b155 b124 b160 (neg2 b106) b125 b161 b123 b27 (neg2 b5) (neg2 b6) (neg2 b225)

theorem d15372 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ ¬ v 21 ∨ v 68 ∨ ¬ v 18 ∨ ¬ v 88 ∨ v 101 ∨ v 33 ∨ v 41 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b223 : v 223 := u6x3 (d15332 v h) (neg2 b88) b33 b115 b41 (neg2 b225)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b66 : ¬ v 66 := u4x3 (d8280 v h) b1 b116 b115
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d15373 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 106 ∨ ¬ v 2 ∨ v 101 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d15374 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 224 ∨ v 116 ∨ ¬ v 2 ∨ v 101 ∨ v 33 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b94 : ¬ v 94 := u5x0 (d15373 v h) (neg2 b106) (neg2 b2) b101 (neg2 b5)
  have b222 : ¬ v 222 := u2x0 h.g30.c3897 b94
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : ¬ v 83 := u3x1 h.g30.c3910 (neg2 b223) b33
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d15375 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 8 ∨ v 20 ∨ v 80 ∨ v 78 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b23 : v 23 := u5x3 h.g13.c1469 b20 (neg2 b73) b78 b80
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  exact u4x4 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d15376 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 124 ∨ v 160 ∨ ¬ v 106 ∨ v 101 ∨ v 33 ∨ v 125 ∨ v 161 ∨ v 156 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b94 : ¬ v 94 := u5x0 (d15373 v h) (neg2 b106) (neg2 b2) b101 (neg2 b5)
  have b222 : ¬ v 222 := u2x0 h.g30.c3897 b94
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b116 : v 116 := u8x2 (d15374 v h) (neg2 b106) b224 (neg2 b2) b101 b33 (neg2 b5) (neg2 b225)
  have b87 : ¬ v 87 := u3x1 h.g30.c3911 (neg2 b223) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d15377 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 218 ∨ ¬ v 220 ∨ ¬ v 77 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b217 : ¬ v 217 := u3x0 h.g30.c3868 (neg2 b77) b32
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  exact u4x4 h.g30.c3888 (neg2 b220) b217 b218 b219

theorem d15378 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 20 ∨ v 80 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u7x0 (d15370 v h) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b105 : ¬ v 105 := u8x0 (d15375 v h) b8 b20 b80 b78 b27 (neg2 b3) (neg2 b17)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b77 : v 77 := u9x3 (d15072 v h) (neg2 b74) b20 b80 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b76 : ¬ v 76 := u12x0 (d15215 v h) b20 (neg2 b74) b233 b125 b197 b161 b123 b195 b231 b19 b159
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b2 : ¬ v 2 := u12x0 (d15376 v h) b124 b160 (neg2 b106) b101 b33 b125 b161 b156 (neg2 b5) (neg2 b6) (neg2 b225)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b32 : v 32 := u5x0 (d15377 v h) b218 (neg2 b220) (neg2 b77) (neg2 b79)
  have b11 : ¬ v 11 := u4x0 h.g1.c83 (neg2 b15) (neg2 b30) (neg2 b32)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  exact u7x7 (d13516 v h) b194 b230 b14 b16 (neg2 b13) (neg2 b15) b122

theorem d15379 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 2 ∨ v 101 ∨ v 33 ∨ v 125 ∨ v 161 ∨ v 156 ∨ v 19 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  exact u12x12 (d15376 v h) (neg2 b2) b124 b160 (neg2 b106) b101 b33 b125 b161 b156 (neg2 b5) (neg2 b6) (neg2 b225)

theorem d15380 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 190 ∨ v 226 ∨ v 18 ∨ v 119 ∨ v 227 ∨ v 191 ∨ v 155 ∨ v 14 ∨ v 118 ∨ v 156 ∨ v 192 ∨ v 120 ∨ v 228 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g43.c5829 b14 b122 b158 b194 b230

theorem d15381 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 20 ∨ v 80 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u7x0 (d15370 v h) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b8 : v 8 := u9x0 (d15378 v h) b20 b80 b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b106 : ¬ v 106 := u11x0 (d15379 v h) (neg2 b2) b101 b33 b125 b161 b156 b19 (neg2 b5) (neg2 b6) (neg2 b225)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b23 : v 23 := u5x3 h.g13.c1469 b20 (neg2 b73) b78 b80
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b76 : ¬ v 76 := u15x0 (d15380 v h) b190 b226 b18 b119 b227 b191 b155 b14 b118 b156 b192 b120 b228 b154
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b265 : v 265 := u7x0 (d15293 v h) b10 b21 b7 b18 b27 b276
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b122 : ¬ v 122 := u3x1 h.g45.c6465 (neg2 b265) b18
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  exact u3x3 h.g46.c6549 (neg2 b275) (neg2 b204) b7

theorem d15382 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 80 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u7x0 (d15370 v h) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : v 8 := u9x0 (d15378 v h) b20 b80 b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b2 : ¬ v 2 := u9x0 (d15381 v h) b20 b80 b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b230 : ¬ v 230 := u5x4 h.g36.c4538 b26 b132 (neg2 b158) b204
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b43 : ¬ v 43 := u4x2 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b47)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  exact u4x4 (d8512 v h) b41 b43 (neg2 b225) (neg2 b199)

theorem d15383 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 226 ∨ v 74 ∨ v 190 ∨ v 18 ∨ v 119 ∨ v 227 ∨ v 191 ∨ v 155 ∨ v 118 ∨ v 156 ∨ v 192 ∨ v 120 ∨ v 228 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 3 ∨ v 154 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b32 : v 32 := u5x4 h.g15.c1739 b27 b29 b74 (neg2 b79)
  have b76 : v 76 := u5x4 h.g15.c1737 b27 b29 b74 (neg2 b79)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g44.c6154 b16 b122 b158 b194 b230

theorem d15384 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 220 ∨ v 224 ∨ v 217 ∨ v 51 ∨ v 77 ∨ ¬ v 20 ∨ v 80 ∨ v 78 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b124 : v 124 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b90 : ¬ v 90 := u3x1 h.g23.c3273 (neg2 b124) b51
  have b222 : ¬ v 222 := u3x0 h.g30.c3902 (neg2 b82) b33
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b91 : v 91 := u2x1 h.g30.c3880 (neg2 b219)
  have b52 : v 52 := u5x0 h.g20.c2658 b77 b78 (neg2 b91) b80
  have b49 : v 49 := u3x2 h.g30.c3912 (neg2 b223) (neg2 b91)
  exact u4x4 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49) (neg2 b52)

theorem d15385 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 80 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b101 : ¬ v 101 := u7x0 (d15370 v h) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u8x0 (d15382 v h) b80 b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b106 : ¬ v 106 := u11x0 (d15379 v h) (neg2 b2) b101 b33 b125 b161 b156 b19 (neg2 b5) (neg2 b6) (neg2 b225)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b89 : ¬ v 89 := u3x1 h.g22.c3133 (neg2 b105) b51
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b200 : ¬ v 200 := u2x0 h.g29.c3756 b89
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b88 : v 88 := u16x0 (d15333 v h) (neg2 b7) b161 b156 b155 b101 b8 b18 b27 b378 b322 b350 b376 b348 b320 b85
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b29 : v 29 := u19x0 (d15383 v h) b226 b74 b190 b18 b119 b227 b191 b155 b118 b156 b192 b120 b228 (neg2 b79) b27 (neg2 b3) b154 (neg2 b25)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b124 : ¬ v 124 := u11x0 (d15384 v h) (neg2 b220) b224 b217 b51 b77 (neg2 b20) b80 b78 b33 (neg2 b225)
  have b160 : v 160 := u23x3 (d15318 v h) b124 b10 b21 b200 b78 (neg2 b14) b129 b201 b81 b130 b202 b125 b161 b80 b8 b77 b18 b27 b159 (neg2 b5) (neg2 b6) b276
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g30.c3910 (neg2 b223) (neg2 b83) b33

theorem d15386 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 7 ∨ v 307 ∨ v 16 ∨ ¬ v 15 ∨ ¬ v 88 ∨ v 4 ∨ v 194 ∨ v 122 ∨ v 130 ∨ v 8 ∨ ¬ v 70 ∨ v 128 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b305 : ¬ v 305 := u3x0 h.g48.c6798 (neg2 b132) b8
  have b131 : v 131 := u5x4 h.g24.c3324 (neg2 b132) b128 b129 b130
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b44 : v 44 := u3x2 h.g24.c3321 (neg2 b131) (neg2 b88)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b48 : ¬ v 48 := u4x3 h.g1.c134 (neg2 b7) (neg2 b15) (neg2 b44)
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d15387 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ v 16 ∨ v 227 ∨ ¬ v 88 ∨ ¬ v 18 ∨ ¬ v 208 ∨ v 122 ∨ v 226 ∨ ¬ v 20 ∨ v 228 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b45 : v 45 := u3x2 h.g55.c7395 (neg2 b377) (neg2 b208)
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b29 : v 29 := u3x2 h.g45.c6516 (neg2 b271) (neg2 b208)
  have b32 : v 32 := u3x2 h.g46.c6519 (neg2 b271) (neg2 b220)
  have b44 : v 44 := u9x0 (d14880 v h) (neg2 b204) b378 b322 b350 b376 b348 b320 b85
  have b48 : ¬ v 48 := u4x3 h.g6.c557 (neg2 b29) (neg2 b32) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b44)
  have b230 : v 230 := u5x4 h.g44.c6175 b16 b122 b48 (neg2 b220)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d15388 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 271 ∨ v 16 ∨ ¬ v 15 ∨ ¬ v 220 ∨ ¬ v 88 ∨ v 4 ∨ v 270 ∨ v 194 ∨ v 122 ∨ v 130 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 70 ∨ v 128 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b307 : ¬ v 307 := u3x0 h.g48.c6817 (neg2 b220) b16
  have b24 : ¬ v 24 := u4x3 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20)
  have b132 : ¬ v 132 := u13x0 (d15386 v h) (neg2 b7) b307 b16 (neg2 b15) (neg2 b88) b4 b194 b122 b130 b8 (neg2 b70) b128
  have b267 : ¬ v 267 := u3x0 h.g45.c6486 (neg2 b220) b24
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d15389 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 194 ∨ ¬ v 275 ∨ v 122 ∨ v 226 ∨ v 130 ∨ ¬ v 20 ∨ v 80 ∨ v 101 ∨ v 128 ∨ ¬ v 79 ∨ v 26 ∨ ¬ v 3 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b271 : ¬ v 271 := u17x0 (d15387 v h) b16 b227 (neg2 b88) (neg2 b18) (neg2 b208) b122 b226 (neg2 b20) b228 b378 b322 b350 b376 b348 b320 b85
  have b7 : ¬ v 7 := u15x0 (d15388 v h) b271 b16 (neg2 b15) (neg2 b220) (neg2 b88) b4 b270 b194 b122 b130 b8 (neg2 b20) (neg2 b70) b128
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b230 : ¬ v 230 := u5x4 h.g36.c4538 b26 b132 (neg2 b158) b204
  exact u7x7 (d13516 v h) b194 b230 b14 b16 (neg2 b13) (neg2 b15) b122

theorem d15390 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u7x0 (d15370 v h) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u8x0 (d15382 v h) b80 b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b2 : ¬ v 2 := u8x0 (d15385 v h) b80 b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b106 : ¬ v 106 := u23x0 (d15389 v h) b194 (neg2 b275) b122 b226 b130 (neg2 b20) b80 b101 b128 (neg2 b79) b26 (neg2 b3) b378 b322 b350 b376 b348 b320 b85 (neg2 b5) (neg2 b6) (neg2 b17)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b59 : v 59 := u5x4 h.g38.c4834 b27 b35 b168 b51
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b63 : ¬ v 63 := u4x3 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d15391 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 80 ∨ ¬ v 70 ∨ v 118 ∨ ¬ v 79 ∨ v 26 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  exact u8x8 (d12277 v h) (neg2 b80) b120 b156 b119 b155 b154 b26 b118

theorem d15392 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b101 : ¬ v 101 := u7x0 (d15370 v h) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : v 80 := u7x0 (d15390 v h) b33 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b4 : v 4 := u7x0 (d15391 v h) (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b29 : v 29 := u5x1 h.g15.c1738 b27 b74 (neg2 b79) (neg2 b80)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b265 : v 265 := u6x0 (d12257 v h) b266 b276 b273 b10 b21
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b43 : ¬ v 43 := u4x3 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42)
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  exact u3x3 h.g23.c3272 (neg2 b124) (neg2 b86) b43

theorem d15393 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 20 ∨ v 80 ∨ ¬ v 101 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b33 : v 33 := u6x0 (d15392 v h) (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b74 : ¬ v 74 := u7x1 (d15081 v h) (neg2 b78) b20 b109 b27 (neg2 b25) (neg2 b17)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b8 : ¬ v 8 := u10x1 (d15367 v h) (neg2 b78) b20 (neg2 b101) b123 (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b37 : ¬ v 37 := u4x3 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33)
  have b75 : v 75 := u5x3 h.g16.c1978 b35 b37 b74 b76
  have b39 : v 39 := u5x3 h.g16.c1984 b35 b37 b74 b76
  have b22 : v 22 := u5x2 h.g13.c1457 b20 b77 (neg2 b75) b80
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  exact u5x5 h.g11.c1216 b8 b77 b12 b14 b80

theorem d15394 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 80 ∨ ¬ v 101 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b33 : v 33 := u6x0 (d15392 v h) (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b78 : ¬ v 78 := u9x0 (d15393 v h) b20 b80 (neg2 b101) (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  have b8 : v 8 := u5x0 h.g11.c1198 b77 b78 b14 b80
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  exact u4x4 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d15395 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 37 ∨ v 114 ∨ ¬ v 78 ∨ v 34 ∨ v 70 ∨ v 217 ∨ ¬ v 33 ∨ ¬ v 79 ∨ v 378 ∨ v 41 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b32 : v 32 := u5x0 (d15362 v h) (neg2 b220) (neg2 b78) b217 (neg2 b79)
  have b40 : v 40 := u5x4 h.g16.c1902 b34 b37 b70 (neg2 b83)
  exact u4x4 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33) (neg2 b40)

theorem d15396 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 269 ∨ v 34 ∨ v 70 ∨ v 36 ∨ v 28 ∨ v 109 ∨ v 217 ∨ ¬ v 101 ∨ ¬ v 33 ∨ ¬ v 79 ∨ v 26 ∨ v 27 ∨ v 19 ∨ v 378 ∨ v 41 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b110 : v 110 := u4x3 (d12746 v h) b106 (neg2 b101) b109
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b29 : v 29 := u5x1 h.g15.c1746 b27 (neg2 b78) (neg2 b79) b76
  have b37 : ¬ v 37 := u4x3 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33)
  have b88 : ¬ v 88 := u12x0 (d15395 v h) b37 b114 (neg2 b78) b34 b70 b217 (neg2 b33) (neg2 b79) b378 b41 (neg2 b25)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b265 : v 265 := u8x2 (d11105 v h) b88 b155 b156 b161 b160 b159 b154
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b168 : ¬ v 168 := u6x1 (d15354 v h) b28 b167 (neg2 b78) (neg2 b79) b164
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b266 : ¬ v 266 := u2x1 h.g56.c7511 (neg2 b265)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d15397 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 101 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b217 : ¬ v 217 := u4x0 (d10790 v h) (neg2 b6) (neg2 b69) (neg2 b5)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b33 : v 33 := u6x0 (d15392 v h) (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b20 : v 20 := u8x0 (d15394 v h) b80 (neg2 b101) (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b18 : v 18 := u10x4 (d15324 v h) (neg2 b33) b80 (neg2 b20) b77 (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b70 : ¬ v 70 := u10x0 (d15323 v h) b36 (neg2 b33) b80 b8 b77 (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b78 : ¬ v 78 := u17x0 (d15396 v h) b269 b34 b70 b36 b28 b109 b217 (neg2 b101) (neg2 b33) (neg2 b79) b26 b27 b19 b378 b41 (neg2 b25)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d15398 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u6x0 (d15392 v h) (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b80 : v 80 := u7x0 (d15397 v h) (neg2 b101) (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u6x0 (d15365 v h) (neg2 b80) b118 (neg2 b79) b26 b154
  have b70 : ¬ v 70 := u7x2 (d15391 v h) b4 (neg2 b80) b118 (neg2 b79) b26 b154
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b81 : v 81 := u14x4 (d15366 v h) (neg2 b80) b70 b109 (neg2 b101) (neg2 b79) b26 b27 b19 (neg2 b3) b159 b154 (neg2 b25) (neg2 b225)
  have b106 : v 106 := u4x0 (d12746 v h) (neg2 b101) b109 b110
  have b34 : v 34 := u3x2 h.g22.c3098 (neg2 b101) (neg2 b81)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  exact u7x7 (d14913 v h) (neg2 b79) b155 b119 b154 b118 b26 (neg2 b80)

theorem d15399 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 20 ∨ v 80 ∨ v 78 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 79 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ v 159 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b105 : ¬ v 105 := u8x0 (d15375 v h) b8 b20 b80 b78 b27 (neg2 b3) (neg2 b17)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b77 : v 77 := u9x3 (d15072 v h) (neg2 b74) b20 b80 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b76 : ¬ v 76 := u12x0 (d15215 v h) b20 (neg2 b74) b233 b125 b197 b161 b123 b195 b231 b19 b159
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b23 : v 23 := u5x3 h.g13.c1469 b20 (neg2 b73) b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1466 b20 (neg2 b73) b78 b80
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b37 : v 37 := u5x1 h.g16.c1996 b35 b38 b75 b76
  have b10 : v 10 := u5x1 h.g12.c1252 b8 b78 b14 b80
  exact u4x4 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33) (neg2 b37)

theorem d15400 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 36 ∨ v 20 ∨ v 80 ∨ v 78 ∨ ¬ v 33 ∨ v 27 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b23 : v 23 := u5x3 h.g13.c1469 b20 (neg2 b73) b78 b80
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  exact u4x4 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33) (neg2 b39)

theorem d15401 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 74 ∨ v 20 ∨ v 80 ∨ v 78 ∨ ¬ v 33 ∨ v 233 ∨ v 125 ∨ v 197 ∨ v 161 ∨ v 27 ∨ v 19 ∨ v 159 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b77 : v 77 := u5x1 h.g13.c1451 b20 (neg2 b74) b23 b80
  have b73 : ¬ v 73 := u5x1 h.g13.c1469 b20 b78 b23 b80
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  exact u12x12 (d15215 v h) (neg2 b76) b20 (neg2 b74) b233 b125 b197 b161 b123 b195 b231 b19 b159

theorem d15402 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 80 ∨ v 78 ∨ v 101 ∨ ¬ v 33 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 164 ∨ v 159 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b8 : v 8 := u13x0 (d15399 v h) b20 b80 b78 b35 (neg2 b33) (neg2 b79) b27 b19 (neg2 b3) b159 (neg2 b25) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b83 : ¬ v 83 := u3x1 h.g22.c3180 (neg2 b111) b36
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b105 : ¬ v 105 := u8x0 (d15400 v h) b36 b20 b80 b78 (neg2 b33) b27 (neg2 b17)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u4x3 (d12861 v h) (neg2 b33) b101 (neg2 b74)
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b165 : ¬ v 165 := u3x0 h.g26.c3535 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b23 : v 23 := u14x0 (d15401 v h) (neg2 b74) b20 b80 b78 (neg2 b33) b233 b125 b197 b161 b27 b19 b159 (neg2 b25)
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  exact u5x5 h.g43.c5991 b31 b132 b168 b204 b240

theorem d15403 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 38 ∨ ¬ v 73 ∨ v 34 ∨ v 142 ∨ ¬ v 106 ∨ v 8 ∨ ¬ v 20 ∨ v 80 ∨ v 78 ∨ v 101 ∨ v 112 ∨ v 177 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b94 : ¬ v 94 := u5x0 (d15373 v h) (neg2 b106) (neg2 b2) b101 (neg2 b5)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b69 : ¬ v 69 := u5x1 h.g11.c1225 b8 b78 b14 b80
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  have b213 : ¬ v 213 := u3x0 h.g30.c3842 (neg2 b73) b23
  have b249 : ¬ v 249 := u3x0 h.g32.c4074 (neg2 b73) b23
  have b72 : v 72 := u5x4 h.g15.c1861 b34 b69 b38 b71
  exact u10x10 (d11682 v h) (neg2 b72) b213 b141 b177 b250 b142 b214 b178 b14 b249

theorem d15404 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u6x0 (d15398 v h) (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u6x0 (d15392 v h) (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b20 : v 20 := u13x0 (d15402 v h) b80 b78 b101 (neg2 b33) (neg2 b79) (neg2 b3) b164 b159 (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b77 : v 77 := u10x5 (d15323 v h) (neg2 b70) b36 (neg2 b33) b80 b8 (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6)
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b2 : ¬ v 2 := u15x0 (d15403 v h) b38 (neg2 b73) b34 b142 (neg2 b106) b8 (neg2 b20) b80 b78 b101 b112 b177 (neg2 b5) (neg2 b6)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  exact u23x23 (d15389 v h) (neg2 b106) b194 (neg2 b275) b122 b226 b130 (neg2 b20) b80 b101 b128 (neg2 b79) b26 (neg2 b3) b378 b322 b350 b376 b348 b320 b85 (neg2 b5) (neg2 b6) (neg2 b17)

theorem d15405 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 198 ∨ v 234 ∨ v 162 ∨ ¬ v 80 ∨ v 101 ∨ v 35 ∨ ¬ v 33 ∨ v 233 ∨ v 197 ∨ v 161 ∨ ¬ v 79 ∨ v 26 ∨ v 19 ∨ ¬ v 3 ∨ v 159 ∨ v 154 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b118 : v 118 := u7x4 (d14913 v h) (neg2 b79) b155 b119 b154 b26 (neg2 b80)
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b69 : ¬ v 69 := u3x1 h.g23.c3228 (neg2 b118) b4
  have b231 : ¬ v 231 := u3x0 h.g31.c3960 (neg2 b81) b35
  have b195 : ¬ v 195 := u3x0 h.g28.c3728 (neg2 b81) b35
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d15407 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b33 : v 33 := u6x0 (d15392 v h) (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b101 : ¬ v 101 := u6x0 (d15398 v h) (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : v 80 := u6x0 (d15404 v h) (neg2 b79) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b106 : ¬ v 106 := u19x0 (d15405 v h) b198 b234 b162 (neg2 b80) b101 b35 (neg2 b33) b233 b197 b161 (neg2 b79) b26 b19 (neg2 b3) b159 b154 (neg2 b25) (neg2 b17)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b4 : v 4 := u7x0 (d15391 v h) (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154
  have b34 : ¬ v 34 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b155 : v 155 := u7x1 (d14913 v h) (neg2 b79) b119 b154 b118 b26 (neg2 b80)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  exact u4x4 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42) (neg2 b43)

theorem d15408 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 266 ∨ ¬ v 80 ∨ v 195 ∨ ¬ v 78 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b75 : ¬ v 75 := u3x1 h.g28.c3742 (neg2 b197) b19
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  exact u6x6 (d12257 v h) b265 b266 b276 b273 b10 b21

theorem d15409 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 10 ∨ ¬ v 83 ∨ v 8 ∨ v 20 ∨ v 193 ∨ v 229 ∨ v 157 ∨ ¬ v 73 ∨ v 191 ∨ v 227 ∨ v 155 ∨ ¬ v 18 ∨ v 190 ∨ v 226 ∨ v 77 ∨ ¬ v 2 ∨ v 79 ∨ ¬ v 3 ∨ v 154 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g1.c99 (neg2 b5) (neg2 b35) (neg2 b37)
  have b12 : ¬ v 12 := u11x0 (d12539 v h) b20 b7 b79 b9 (neg2 b18) (neg2 b73) (neg2 b3) (neg2 b2) (neg2 b6) (neg2 b5)
  have b16 : v 16 := u5x4 h.g12.c1266 b8 b10 b12 b79
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  exact u5x5 h.g10.c968 b7 b77 b11 b79 b15

theorem d15410 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 165 ∨ v 167 ∨ v 272 ∨ ¬ v 125 ∨ v 269 ∨ v 266 ∨ ¬ v 80 ∨ v 119 ∨ v 155 ∨ ¬ v 2 ∨ v 118 ∨ v 26 ∨ v 164 ∨ v 154 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inl z))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : v 125 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b120 : v 120 := u8x1 (d12277 v h) (neg2 b80) b156 b119 b155 b154 b26 b118
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b166 : v 166 := u5x3 h.g26.c3556 (neg2 b168) b164 b165 b167
  have b87 : v 87 := u2x1 h.g26.c3540 (neg2 b166)
  have b43 : v 43 := u3x2 h.g24.c3280 (neg2 b125) (neg2 b87)
  have b42 : v 42 := u3x2 h.g23.c3247 (neg2 b120) (neg2 b87)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d15411 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 8 ∨ v 20 ∨ ¬ v 101 ∨ v 81 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b70 : ¬ v 70 := u3x1 h.g22.c3170 (neg2 b110) b8
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b18 : v 18 := u5x3 (d15330 v h) (neg2 b101) b111 b109 b27
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b80 : v 80 := u8x0 (d12652 v h) (neg2 b73) (neg2 b5) (neg2 b18) b79 (neg2 b69) (neg2 b2) (neg2 b6)
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b191 : ¬ v 191 := u3x0 h.g28.c3702 (neg2 b78) b26
  have b119 : ¬ v 119 := u3x0 h.g23.c3238 (neg2 b78) b26
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u10x0 (d15408 v h) b266 (neg2 b80) b195 (neg2 b78) b27 b19 (neg2 b3) (neg2 b25) (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b75 : ¬ v 75 := u3x1 h.g23.c3278 (neg2 b125) b19
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b35 : ¬ v 35 := u22x0 (d15409 v h) b10 (neg2 b83) b8 b20 b193 b229 b157 (neg2 b73) b191 b227 b155 (neg2 b18) b190 b226 b77 (neg2 b2) b79 (neg2 b3) b154 (neg2 b5) (neg2 b6)
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b37 : v 37 := u5x1 h.g40.c5314 b21 b163 b199 b235
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b156 : v 156 := u16x0 (d15410 v h) b165 b167 b272 (neg2 b125) b269 b266 (neg2 b80) b119 b155 (neg2 b2) b118 b26 b164 b154 (neg2 b5)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b43 : v 43 := u3x2 h.g24.c3280 (neg2 b125) (neg2 b87)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b194 : ¬ v 194 := u3x1 h.g52.c7160 (neg2 b349) b42
  have b12 : ¬ v 12 := u11x0 (d12539 v h) b20 b7 b79 b9 (neg2 b18) (neg2 b73) (neg2 b3) (neg2 b2) (neg2 b6) (neg2 b5)
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b72 : ¬ v 72 := u5x4 h.g11.c1211 b8 b77 b12 b79
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b45 : v 45 := u5x1 h.g17.c2225 b42 b70 (neg2 b87) b72
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  exact u4x4 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44) (neg2 b45)

theorem d15412 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 7 ∨ ¬ v 13 ∨ v 10 ∨ ¬ v 216 ∨ v 8 ∨ v 20 ∨ v 193 ∨ v 229 ∨ v 157 ∨ v 121 ∨ ¬ v 73 ∨ v 191 ∨ v 119 ∨ v 227 ∨ v 155 ∨ ¬ v 18 ∨ ¬ v 110 ∨ v 190 ∨ v 226 ∨ v 77 ∨ ¬ v 2 ∨ v 375 ∨ v 81 ∨ v 79 ∨ ¬ v 3 ∨ v 154 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b83 : ¬ v 83 := u22x2 (d15409 v h) (neg2 b35) b10 b8 b20 b193 b229 b157 (neg2 b73) b191 b227 b155 (neg2 b18) b190 b226 b77 (neg2 b2) b79 (neg2 b3) b154 (neg2 b5) (neg2 b6)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b374 : ¬ v 374 := u3x0 h.g55.c7372 (neg2 b216) b39
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b373 : v 373 := u4x1 h.g55.c7381 (neg2 b84) b374 b375
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u3x3 h.g55.c7359 (neg2 b373) (neg2 b158) b34

theorem d15413 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 265 ∨ v 8 ∨ v 20 ∨ ¬ v 101 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b18 : v 18 := u5x3 (d15330 v h) (neg2 b101) b111 b109 b27
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b80 : v 80 := u8x0 (d12652 v h) (neg2 b73) (neg2 b5) (neg2 b18) b79 (neg2 b69) (neg2 b2) (neg2 b6)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b163 : v 163 := u9x0 (d15411 v h) b8 b20 (neg2 b101) b81 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b266 : v 266 := u10x1 (d15408 v h) b265 (neg2 b80) b195 (neg2 b78) b27 b19 (neg2 b3) (neg2 b25) (neg2 b225)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b191 : ¬ v 191 := u3x0 h.g28.c3702 (neg2 b78) b26
  have b119 : ¬ v 119 := u3x0 h.g23.c3238 (neg2 b78) b26
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b35 : ¬ v 35 := u29x0 (d15412 v h) (neg2 b7) (neg2 b13) b10 (neg2 b216) b8 b20 b193 b229 b157 b121 (neg2 b73) b191 b119 b227 b155 (neg2 b18) (neg2 b110) b190 b226 b77 (neg2 b2) b375 b81 b79 (neg2 b3) b154 (neg2 b5) (neg2 b6)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b83 : ¬ v 83 := u3x1 h.g26.c3512 (neg2 b161) b35
  have b39 : v 39 := u8x0 (d14602 v h) b83 b317 b373 (neg2 b216) b375 b319 b81
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b36 : ¬ v 36 := u4x2 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b39)
  have b204 : ¬ v 204 := u6x4 (d10324 v h) b36 b35 (neg2 b225) b33 (neg2 b163)
  have b59 : v 59 := u5x4 h.g38.c4837 b27 b35 (neg2 b163) b204
  have b58 : v 58 := u5x4 h.g36.c4584 b26 b34 b168 b204
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d15414 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 8 ∨ v 20 ∨ ¬ v 101 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b18 : v 18 := u5x3 (d15330 v h) (neg2 b101) b111 b109 b27
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b80 : v 80 := u8x0 (d12652 v h) (neg2 b73) (neg2 b5) (neg2 b18) b79 (neg2 b69) (neg2 b2) (neg2 b6)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b163 : v 163 := u9x0 (d15411 v h) b8 b20 (neg2 b101) b81 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b266 : v 266 := u10x1 (d15408 v h) b265 (neg2 b80) b195 (neg2 b78) b27 b19 (neg2 b3) (neg2 b25) (neg2 b225)
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b267 : ¬ v 267 := u2x1 h.g56.c7514 (neg2 b266)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b7 : ¬ v 7 := u10x0 (d15413 v h) b265 b8 b20 (neg2 b101) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  exact u5x5 (d10668 v h) b267 b20 b265 b269 b271

theorem d15415 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 20 ∨ ¬ v 101 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b18 : v 18 := u5x3 (d15330 v h) (neg2 b101) b111 b109 b27
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b80 : v 80 := u8x0 (d12652 v h) (neg2 b73) (neg2 b5) (neg2 b18) b79 (neg2 b69) (neg2 b2) (neg2 b6)
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b191 : ¬ v 191 := u3x0 h.g28.c3702 (neg2 b78) b26
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b163 : v 163 := u9x0 (d15411 v h) b8 b20 (neg2 b101) b81 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b265 : v 265 := u9x0 (d15414 v h) b8 b20 (neg2 b101) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  exact u22x22 (d15409 v h) (neg2 b35) b10 (neg2 b83) b8 b20 b193 b229 b157 (neg2 b73) b191 b227 b155 (neg2 b18) b190 b226 b77 (neg2 b2) b79 (neg2 b3) b154 (neg2 b5) (neg2 b6)

theorem d15416 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 10 ∨ v 21 ∨ v 7 ∨ v 20 ∨ ¬ v 80 ∨ v 195 ∨ ¬ v 78 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b266 : v 266 := u10x1 (d15408 v h) b265 (neg2 b80) b195 (neg2 b78) b27 b19 (neg2 b3) (neg2 b25) (neg2 b225)
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b267 : ¬ v 267 := u2x1 h.g56.c7514 (neg2 b266)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b271 : v 271 := u5x4 (d10668 v h) b267 b20 b265 b269
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  exact u3x3 h.g46.c6549 (neg2 b275) (neg2 b204) b7

theorem d15417 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 101 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b18 : v 18 := u5x3 (d15330 v h) (neg2 b101) b111 b109 b27
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b80 : v 80 := u8x0 (d12652 v h) (neg2 b73) (neg2 b5) (neg2 b18) b79 (neg2 b69) (neg2 b2) (neg2 b6)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b119 : ¬ v 119 := u3x0 h.g23.c3238 (neg2 b78) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b236 : ¬ v 236 := u3x0 h.g31.c3991 (neg2 b73) b20
  have b200 : ¬ v 200 := u3x0 h.g29.c3759 (neg2 b73) b20
  have b8 : v 8 := u8x0 (d15415 v h) b20 (neg2 b101) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b75 : ¬ v 75 := u11x0 (d15291 v h) b203 b167 b239 b132 b28 b200 b236 (neg2 b78) b20 b164
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b265 : v 265 := u13x0 (d15416 v h) b10 b21 b7 b20 (neg2 b80) b195 (neg2 b78) b27 b19 (neg2 b3) (neg2 b25) (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b266 : ¬ v 266 := u2x1 h.g56.c7511 (neg2 b265)
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b156 : v 156 := u16x0 (d15410 v h) b165 b167 b272 (neg2 b125) b269 b266 (neg2 b80) b119 b155 (neg2 b2) b118 b26 b164 b154 (neg2 b5)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : v 43 := u3x2 h.g24.c3280 (neg2 b125) (neg2 b87)
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b240 : v 240 := u5x4 h.g36.c4546 b26 b132 b42 b204
  exact u5x5 h.g32.c4020 (neg2 b240) b236 b237 b238 b239

theorem d15418 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 7 ∨ ¬ v 80 ∨ v 195 ∨ ¬ v 78 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ v 159 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b266 : v 266 := u10x1 (d15408 v h) b265 (neg2 b80) b195 (neg2 b78) b27 b19 (neg2 b3) (neg2 b25) (neg2 b225)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b267 : ¬ v 267 := u2x1 h.g56.c7514 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b172 : ¬ v 172 := u7x2 (d15092 v h) (neg2 b29) b270 b269 (neg2 b3) (neg2 b25) (neg2 b17)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  exact u2x2 h.g46.c6537 (neg2 b274) b172

theorem d15419 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b18 : v 18 := u5x3 (d15330 v h) (neg2 b101) b111 b109 b27
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b119 : ¬ v 119 := u3x0 h.g23.c3238 (neg2 b78) b26
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b80 : v 80 := u8x0 (d12652 v h) (neg2 b73) (neg2 b5) (neg2 b18) b79 (neg2 b69) (neg2 b2) (neg2 b6)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b20 : v 20 := u7x0 (d15417 v h) (neg2 b101) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b236 : ¬ v 236 := u4x1 (d10932 v h) (neg2 b69) (neg2 b20) (neg2 b17)
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b265 : v 265 := u11x0 (d15418 v h) b7 (neg2 b80) b195 (neg2 b78) b27 b19 (neg2 b3) b159 (neg2 b25) (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b266 : ¬ v 266 := u2x1 h.g56.c7511 (neg2 b265)
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b156 : v 156 := u16x0 (d15410 v h) b165 b167 b272 (neg2 b125) b269 b266 (neg2 b80) b119 b155 (neg2 b2) b118 b26 b164 b154 (neg2 b5)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  exact u10x10 (d12972 v h) (neg2 b78) b28 b167 b239 b204 b166 b238 b236 b164 b132

theorem d15420 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 80 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u6x0 (d15419 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b20 : v 20 := u8x4 (d15247 v h) b80 b8 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : v 88 := u16x0 (d15333 v h) (neg2 b7) b161 b156 b155 b101 b8 b18 b27 b378 b322 b350 b376 b348 b320 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b68 : v 68 := u9x2 (d15267 v h) (neg2 b88) (neg2 b10) b33 (neg2 b107) (neg2 b3) b41 (neg2 b6) (neg2 b225)
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b52 : v 52 := u13x0 (d15262 v h) b78 (neg2 b68) (neg2 b109) (neg2 b10) b80 b33 (neg2 b220) (neg2 b107) b79 (neg2 b3) (neg2 b6) (neg2 b225)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b49 : ¬ v 49 := u4x2 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  exact u4x4 h.g30.c3888 (neg2 b220) b217 b218 b219

theorem d15421 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 82 ∨ v 345 ∨ v 43 ∨ v 35 ∨ v 127 ∨ ¬ v 45 ∨ ¬ v 37 ∨ ¬ v 275 ∨ ¬ v 20 ∨ v 231 ∨ ¬ v 7 ∨ v 347 ∨ v 81 ∨ v 378 ∨ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b40 : v 40 := u3x2 h.g52.c7140 (neg2 b346) (neg2 b220)
  have b24 : ¬ v 24 := u4x3 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20)
  have b48 : v 48 := u5x2 h.g44.c6256 b24 b127 (neg2 b220) b235
  exact u4x4 h.g7.c641 (neg2 b37) (neg2 b40) (neg2 b45) (neg2 b48)

theorem d15423 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 155 ∨ v 43 ∨ v 68 ∨ ¬ v 158 ∨ ¬ v 10 ∨ v 33 ∨ ¬ v 3 ∨ v 41 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b88 : ¬ v 88 := u9x0 (d15267 v h) (neg2 b10) b68 b33 (neg2 b107) (neg2 b3) b41 (neg2 b6) (neg2 b225)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d15424 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u6x0 (d15419 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : v 20 := u8x4 (d15247 v h) b80 b8 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b2 : ¬ v 2 := u7x0 (d15420 v h) b80 b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b267 : ¬ v 267 := u3x0 h.g45.c6483 (neg2 b208) b21
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b359 : ¬ v 359 := u3x0 h.g53.c7246 (neg2 b208) b9
  have b331 : ¬ v 331 := u3x0 h.g51.c7014 (neg2 b208) b9
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b68 : ¬ v 68 := u5x0 h.g53.c7257 b357 b358 b359 b360
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b127 : ¬ v 127 := u3x1 h.g45.c6499 (neg2 b269) b27
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b43 : ¬ v 43 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b45)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b107 : ¬ v 107 := u11x0 (d15423 v h) b155 b43 b68 (neg2 b158) (neg2 b10) b33 (neg2 b3) b41 (neg2 b6) (neg2 b225)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b162 : ¬ v 162 := u16x0 (d15421 v h) b82 b345 b43 b35 b127 (neg2 b45) (neg2 b37) (neg2 b275) (neg2 b20) b231 (neg2 b7) b347 b81 b378 b376
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b83 : ¬ v 83 := u3x1 h.g26.c3512 (neg2 b161) b35
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b39 : v 39 := u8x0 (d14602 v h) b83 b317 b373 (neg2 b216) b375 b319 b81
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b23 : ¬ v 23 := u4x3 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20)
  have b47 : ¬ v 47 := u4x3 h.g7.c640 (neg2 b37) (neg2 b39) (neg2 b45)
  exact u5x5 h.g43.c5931 b23 b127 b47 (neg2 b216) b235

theorem d15425 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 18 ∨ v 119 ∨ v 155 ∨ ¬ v 80 ∨ v 118 ∨ v 26 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  exact u8x8 (d12277 v h) (neg2 b80) b120 b156 b119 b155 b154 b26 b118

theorem d15426 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 4 ∨ ¬ v 80 ∨ v 101 ∨ v 118 ∨ v 111 ∨ v 26 ∨ v 27 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : ¬ v 75 := u8x0 (d15425 v h) b18 b119 b155 (neg2 b80) b118 b26 b154
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b77 : ¬ v 77 := u5x1 h.g15.c1708 b27 b74 b75 (neg2 b80)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d15427 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 161 ∨ v 12 ∨ v 195 ∨ v 222 ∨ v 124 ∨ v 160 ∨ v 196 ∨ v 73 ∨ v 155 ∨ ¬ v 2 ∨ v 157 ∨ ¬ v 80 ∨ v 33 ∨ v 27 ∨ v 19 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b75 : ¬ v 75 := u3x1 h.g28.c3742 (neg2 b197) b19
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b30 : v 30 := u5x2 h.g14.c1699 b27 b73 b75 (neg2 b80)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b125 : ¬ v 125 := u3x0 h.g24.c3281 (neg2 b91) b51
  have b224 : ¬ v 224 := u12x0 (d15217 v h) b115 b319 b22 b12 b33 b124 b160 b125 b161 b123 b41
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d15428 (v : Nat → Prop) (h : Inputs v) : v 161 ∨ v 12 ∨ v 195 ∨ v 222 ∨ v 196 ∨ ¬ v 106 ∨ v 73 ∨ v 165 ∨ v 119 ∨ v 155 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 33 ∨ v 26 ∨ v 27 ∨ v 19 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b161 : ¬ v 161 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u20x0 (d15427 v h) b161 b12 b195 b222 b124 b160 b196 b73 b155 (neg2 b2) b157 (neg2 b80) b33 b27 b19 b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b269 : ¬ v 269 := u3x0 h.g45.c6499 (neg2 b127) b27
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b88 : ¬ v 88 := u3x1 h.g31.c3919 (neg2 b224) b41
  have b84 : ¬ v 84 := u3x1 h.g31.c3918 (neg2 b224) b33
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b156 : v 156 := u16x0 (d15410 v h) b165 b167 b272 (neg2 b125) b269 b266 (neg2 b80) b119 b155 (neg2 b2) b118 b26 b164 b154 (neg2 b5)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  exact u2x2 h.g23.c3201 (neg2 b114) b82

theorem d15429 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 73 ∨ v 165 ∨ v 119 ∨ v 155 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 101 ∨ v 33 ∨ v 111 ∨ v 26 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b107 : ¬ v 107 := u2x1 h.g56.c7478 (neg2 b106)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b94 : ¬ v 94 := u5x0 (d15373 v h) (neg2 b106) (neg2 b2) b101 (neg2 b5)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b222 : ¬ v 222 := u2x0 h.g30.c3897 b94
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b161 : v 161 := u20x0 (d15428 v h) b12 b195 b222 b196 (neg2 b106) b73 b165 b119 b155 (neg2 b2) (neg2 b80) b33 b26 b27 b19 b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : ¬ v 84 := u3x1 h.g31.c3918 (neg2 b224) b33
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d15430 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 36 ∨ v 34 ∨ v 190 ∨ v 226 ∨ v 8 ∨ v 227 ∨ v 191 ∨ v 155 ∨ v 193 ∨ v 229 ∨ v 157 ∨ v 154 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  exact u5x5 h.g38.c4989 b8 b36 b158 b194 b230

theorem d15431 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 77 ∨ ¬ v 107 ∨ ¬ v 7 ∨ v 8 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 101 ∨ v 81 ∨ v 79 ∨ v 26 ∨ v 154 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b83 : ¬ v 83 := u13x0 (d15430 v h) b36 b34 b190 b226 b8 b227 b191 b155 b193 b229 b157 b154
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b156 : v 156 := u8x2 (d12277 v h) (neg2 b80) b120 b119 b155 b154 b26 b118
  have b37 : v 37 := u5x1 h.g17.c2060 b36 b78 b79 (neg2 b84)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b16 : v 16 := u5x4 h.g12.c1248 b8 b10 b78 b79
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b48 : ¬ v 48 := u4x3 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b43)
  exact u5x5 h.g18.c2386 b44 b45 b78 b79 b48

theorem d15432 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 107 ∨ ¬ v 7 ∨ v 8 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 101 ∨ v 81 ∨ v 79 ∨ v 26 ∨ v 154 ∨ v 350 ∨ v 348 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b35 : ¬ v 35 := u14x0 (d15431 v h) (neg2 b77) (neg2 b107) (neg2 b7) b8 (neg2 b2) (neg2 b80) b101 b81 b79 b26 b154 (neg2 b5) (neg2 b6)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b156 : v 156 := u8x2 (d12277 v h) (neg2 b80) b120 b119 b155 b154 b26 b118
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b194 : ¬ v 194 := u3x1 h.g52.c7160 (neg2 b349) b42
  have b230 : v 230 := u5x4 h.g38.c4953 b8 b122 b44 b194
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d15433 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 8 ∨ v 20 ∨ v 78 ∨ ¬ v 70 ∨ v 79 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  exact u4x4 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d15434 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 105 ∨ v 165 ∨ v 119 ∨ v 155 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 80 ∨ v 101 ∨ v 33 ∨ v 111 ∨ v 26 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inl z))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b73 : v 73 := u18x1 (d15429 v h) (neg2 b106) b165 b119 b155 (neg2 b2) (neg2 b80) b101 b33 b111 b26 b27 b19 (neg2 b3) b41 (neg2 b25) (neg2 b5) (neg2 b225)
  exact u3x3 h.g22.c3163 (neg2 b109) (neg2 b73) b20

theorem d15435 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 2 ∨ v 20 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b101 : ¬ v 101 := u6x0 (d15419 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u6x0 (d15424 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b18 : v 18 := u9x0 (d15426 v h) b4 (neg2 b80) b101 b118 b111 b26 b27 b154
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b77 : v 77 := u8x0 (d15433 v h) b8 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b107 : v 107 := u19x0 (d15434 v h) b105 b165 b119 b155 (neg2 b2) b20 (neg2 b80) b101 b33 b111 b26 b27 b19 (neg2 b3) b41 (neg2 b25) (neg2 b5) (neg2 b225)
  have b7 : ¬ v 7 := u15x2 (d15432 v h) (neg2 b77) (neg2 b107) b8 (neg2 b2) (neg2 b80) b101 b81 b79 b26 b154 b350 b348 (neg2 b5) (neg2 b6)
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b10 : v 10 := u5x1 h.g12.c1266 b8 b12 b79 b16
  have b21 : v 21 := u5x1 h.g13.c1492 b20 b78 b79 b24
  exact u4x4 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17) (neg2 b21)

theorem d15436 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 20 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u6x0 (d15424 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u6x0 (d15419 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b18 : v 18 := u9x0 (d15426 v h) b4 (neg2 b80) b101 b118 b111 b26 b27 b154
  have b8 : v 8 := u8x0 (d15435 v h) (neg2 b2) b20 b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b76 : ¬ v 76 := u3x1 h.g22.c3187 (neg2 b112) b20
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b77 : v 77 := u5x1 h.g13.c1438 b20 b78 b79 b24
  have b73 : ¬ v 73 := u5x1 h.g13.c1465 b20 b78 b79 b24
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b74 : ¬ v 74 := u13x0 (d15101 v h) b235 b161 b197 b125 b198 b162 b126 b123 b159 b195 b20 b19
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d15437 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 13 ∨ ¬ v 156 ∨ ¬ v 31 ∨ v 14 ∨ v 8 ∨ v 194 ∨ v 2 ∨ ¬ v 80 ∨ v 101 ∨ v 111 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u2x1 h.g56.c7478 (neg2 b106)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b69 : ¬ v 69 := u3x1 h.g22.c3162 (neg2 b109) b8
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  exact u7x7 (d13516 v h) b194 b230 b14 b16 (neg2 b13) (neg2 b15) b122

theorem d15438 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 7 ∨ v 8 ∨ v 20 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b80 : v 80 := u6x0 (d15424 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u6x0 (d15419 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b77 : v 77 := u8x0 (d15433 v h) b8 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b14 : ¬ v 14 := u8x0 (d15021 v h) (neg2 b77) (neg2 b80) (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b2 : ¬ v 2 := u7x0 (d15436 v h) b20 b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b31 : v 31 := u7x0 (d15026 v h) b214 b250 b142 b180 (neg2 b77) (neg2 b80)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b88 : ¬ v 88 := u6x0 (d15332 v h) b33 b115 b223 b41 (neg2 b225)
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b28 : ¬ v 28 := u4x2 h.g0.c77 (neg2 b7) (neg2 b13) (neg2 b31)
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b200 : ¬ v 200 := u3x0 h.g29.c3760 (neg2 b77) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b106 : ¬ v 106 := u16x0 (d15437 v h) (neg2 b13) (neg2 b156) (neg2 b31) b14 b8 b194 b2 (neg2 b80) b101 b111 b26 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  have b204 : v 204 := u10x4 (d12969 v h) b8 (neg2 b70) b167 b239 b166 b238 b236 b164 b132
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d15439 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ v 231 ∨ v 105 ∨ v 2 ∨ v 234 ∨ v 101 ∨ v 33 ∨ ¬ v 3 ∨ v 41 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inl z))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b106 : ¬ v 106 := u3x1 (d13133 v h) (neg2 b155) b101
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b321 : v 321 := u4x2 h.g50.c6942 (neg2 b86) b320 b322
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b45 : v 45 := u3x2 h.g50.c6931 (neg2 b321) (neg2 b208)
  have b43 : ¬ v 43 := u4x3 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b34 : ¬ v 34 := u4x0 h.g7.c626 (neg2 b37) (neg2 b42) (neg2 b45)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u5x5 h.g35.c4510 b18 b34 (neg2 b158) b199 b235

theorem d15440 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 20 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b2 : ¬ v 2 := u7x0 (d15436 v h) b20 b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u6x0 (d15424 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b101 : ¬ v 101 := u6x0 (d15419 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b77 : v 77 := u8x0 (d15433 v h) b8 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b14 : ¬ v 14 := u8x0 (d15021 v h) (neg2 b77) (neg2 b80) (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b155 : ¬ v 155 := u11x0 (d15439 v h) b231 b105 b2 b234 b101 b33 (neg2 b3) b41 (neg2 b6) (neg2 b225)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b7 : ¬ v 7 := u9x1 (d15438 v h) (neg2 b156) b8 b20 b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b230 : ¬ v 230 := u5x4 h.g36.c4538 b26 b132 (neg2 b158) b204
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  exact u7x7 (d13516 v h) b194 b230 b14 b16 (neg2 b13) (neg2 b15) b122

theorem d15441 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u6x0 (d15419 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b2 : ¬ v 2 := u7x0 (d15436 v h) b20 b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b8 : v 8 := u7x0 (d15440 v h) b20 b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b230 : ¬ v 230 := u5x4 h.g36.c4538 b26 b132 (neg2 b158) b204
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b43 : ¬ v 43 := u4x2 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b48)
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d15442 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 345 ∨ v 383 ∨ v 382 ∨ ¬ v 10 ∨ ¬ v 107 ∨ v 68 ∨ ¬ v 15 ∨ v 33 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inl z))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b224 : v 224 := u8x4 (d15259 v h) (neg2 b83) b68 (neg2 b10) b33 (neg2 b107) (neg2 b6) (neg2 b225)
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b40 : ¬ v 40 := u4x3 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b35)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b220 : ¬ v 220 := u3x1 h.g52.c7140 (neg2 b346) b40
  have b384 : v 384 := u4x3 h.g56.c7456 (neg2 b96) b382 b383
  exact u2x2 h.g56.c7448 (neg2 b384) b220

theorem d15443 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u6x0 (d15441 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u6x0 (d15424 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b101 : ¬ v 101 := u6x0 (d15419 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b18 : v 18 := u9x0 (d15426 v h) b4 (neg2 b80) b101 b118 b111 b26 b27 b154
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b68 : ¬ v 68 := u4x2 (d7899 v h) b79 b78 b7
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b72 : ¬ v 72 := u3x1 h.g22.c3186 (neg2 b112) b8
  have b77 : v 77 := u5x1 h.g11.c1203 b8 (neg2 b70) b79 b16
  have b10 : v 10 := u5x1 h.g12.c1248 b8 b78 b79 b16
  have b69 : ¬ v 69 := u5x1 h.g11.c1230 b8 (neg2 b70) b79 b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b14 : ¬ v 14 := u8x0 (d15021 v h) (neg2 b77) (neg2 b80) (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b88 : ¬ v 88 := u9x0 (d15267 v h) (neg2 b10) b68 b33 (neg2 b107) (neg2 b3) b41 (neg2 b6) (neg2 b225)
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b382 : ¬ v 382 := u2x0 h.g55.c7432 b148
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b83 : ¬ v 83 := u12x0 (d15442 v h) b345 b383 b382 (neg2 b10) (neg2 b107) b68 (neg2 b15) b33 (neg2 b5) (neg2 b6) (neg2 b225)
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b156 : v 156 := u8x2 (d12277 v h) (neg2 b80) b120 b119 b155 b154 b26 b118
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b59 : ¬ v 59 := u7x0 (d10877 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b51 : ¬ v 51 := u7x0 (d10878 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  exact u5x5 h.g37.c4780 b27 b132 b168 b51 b59

theorem d15444 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 23 ∨ ¬ v 13 ∨ ¬ v 156 ∨ ¬ v 7 ∨ v 194 ∨ v 2 ∨ v 8 ∨ ¬ v 80 ∨ v 101 ∨ v 111 ∨ v 26 ∨ v 27 ∨ ¬ v 3 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b31 : v 31 := u7x0 (d15026 v h) b214 b250 b142 b180 (neg2 b77) (neg2 b80)
  have b106 : ¬ v 106 := u16x0 (d15437 v h) (neg2 b13) (neg2 b156) (neg2 b31) b14 b8 b194 b2 (neg2 b80) b101 b111 b26 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b240 : ¬ v 240 := u5x4 h.g38.c4954 b8 b122 b44 b194
  have b127 : v 127 := u5x1 h.g43.c5931 b23 b47 (neg2 b216) b235
  exact u5x5 h.g37.c4799 b27 (neg2 b127) b168 b204 b240

theorem d15445 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 7 ∨ ¬ v 275 ∨ v 2 ∨ ¬ v 20 ∨ ¬ v 80 ∨ v 101 ∨ v 79 ∨ v 26 ∨ v 27 ∨ ¬ v 3 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b23 : ¬ v 23 := u4x3 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20)
  have b77 : ¬ v 77 := u24x0 (d15444 v h) b23 (neg2 b13) (neg2 b156) (neg2 b7) b194 b2 b8 (neg2 b80) b101 b111 b26 b27 (neg2 b3) b378 b322 b350 b376 b348 b320 b85 (neg2 b5) (neg2 b6) (neg2 b17)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b59 : ¬ v 59 := u6x3 (d14898 v h) b79 b78 (neg2 b6) b77 (neg2 b5)
  have b35 : ¬ v 35 := u7x0 (d12455 v h) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5) b78
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b204 : v 204 := u5x3 h.g38.c4828 b27 b35 b168 b59
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b44 : v 44 := u9x0 (d14880 v h) (neg2 b204) b378 b322 b350 b376 b348 b320 b85
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d15446 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b2 : ¬ v 2 := u6x0 (d15443 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b20 : v 20 := u6x0 (d15441 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u6x0 (d15424 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b101 : ¬ v 101 := u6x0 (d15419 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b156 : ¬ v 156 := u21x0 (d15445 v h) (neg2 b7) (neg2 b275) b2 (neg2 b20) (neg2 b80) b101 b79 b26 b27 (neg2 b3) b378 b322 b350 b376 b348 b320 b85 (neg2 b5) (neg2 b6) (neg2 b17)
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b321 : v 321 := u4x2 h.g50.c6942 (neg2 b86) b320 b322
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b212 : v 212 := u2x1 h.g50.c6926 (neg2 b321)
  have b45 : v 45 := u3x2 h.g50.c6931 (neg2 b321) (neg2 b208)
  have b43 : ¬ v 43 := u4x3 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b34 : ¬ v 34 := u4x0 h.g7.c626 (neg2 b37) (neg2 b42) (neg2 b45)
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : v 235 := u5x4 h.g35.c4510 b18 b34 (neg2 b158) b199
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b283 : ¬ v 283 := u3x0 h.g47.c6616 (neg2 b212) b22
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  exact u10x10 (d10486 v h) b18 b283 b367 b339 b368 b340 b284 b19 b267 b2

theorem d15447 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b101 : ¬ v 101 := u6x0 (d15419 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b80 : v 80 := u6x0 (d15424 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u6x0 (d15441 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b2 : ¬ v 2 := u6x0 (d15443 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b7 : ¬ v 7 := u6x0 (d15446 v h) b33 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b68 : ¬ v 68 := u4x2 (d7899 v h) b79 b78 b7
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b240 : v 240 := u5x4 h.g35.c4528 b26 b132 b168 b204
  have b59 : v 59 := u5x4 h.g37.c4774 b27 b132 b168 b204
  have b10 : v 10 := u5x1 h.g12.c1248 b8 b78 b79 b16
  have b238 : v 238 := u5x3 h.g32.c4020 (neg2 b240) b236 b237 b239
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b67 : ¬ v 67 := u3x1 h.g31.c4005 (neg2 b238) b7
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d15448 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 80 ∨ v 79 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u7x1 (d15290 v h) b80 b79 b77 b27 (neg2 b5) (neg2 b6)
  have b18 : v 18 := u5x3 (d15330 v h) (neg2 b101) b111 b109 b27
  have b105 : v 105 := u6x4 (d15256 v h) b80 (neg2 b69) b8 b79 b27
  have b73 : ¬ v 73 := u8x1 (d12652 v h) b80 (neg2 b5) (neg2 b18) b79 (neg2 b69) (neg2 b2) (neg2 b6)
  exact u2x2 h.g22.c3127 (neg2 b105) b73

theorem d15449 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 33 ∨ v 79 ∨ v 26 ∨ v 27 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u7x0 (d15448 v h) b80 b79 b26 b27 (neg2 b5) (neg2 b6)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : v 20 := u8x4 (d15247 v h) b80 b8 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  exact u5x5 h.g17.c2059 b36 b37 b78 b79 b80

theorem d15450 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 8 ∨ ¬ v 101 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u5x0 (d15447 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b18 : v 18 := u5x3 (d15330 v h) (neg2 b101) b111 b109 b27
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b80 : v 80 := u9x0 (d15449 v h) (neg2 b33) b79 b26 b27 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b74 : ¬ v 74 := u3x1 h.g22.c3171 (neg2 b110) b20
  have b163 : v 163 := u9x0 (d15411 v h) b8 b20 (neg2 b101) b81 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b33)
  have b76 : v 76 := u5x4 h.g16.c1978 b35 b37 b74 b75
  have b40 : v 40 := u5x4 h.g16.c1980 b35 b37 b74 b75
  have b22 : v 22 := u5x2 h.g13.c1455 b20 b77 b79 (neg2 b76)
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  exact u5x5 h.g12.c1266 b8 b10 b12 b79 b16

theorem d15451 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 101 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b33 : v 33 := u5x0 (d15447 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b18 : v 18 := u5x3 (d15330 v h) (neg2 b101) b111 b109 b27
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b191 : ¬ v 191 := u3x0 h.g28.c3702 (neg2 b78) b26
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b80 : v 80 := u9x0 (d15449 v h) (neg2 b33) b79 b26 b27 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17)
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b20 : v 20 := u7x0 (d15450 v h) b8 (neg2 b101) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b7 : ¬ v 7 := u6x3 (d15001 v h) (neg2 b18) (neg2 b20) (neg2 b78) (neg2 b25) (neg2 b17)
  have b83 : ¬ v 83 := u13x0 (d15430 v h) b36 b34 b190 b226 b8 b227 b191 b155 b193 b229 b157 b154
  have b265 : v 265 := u11x0 (d15418 v h) b7 (neg2 b80) b195 (neg2 b78) b27 b19 (neg2 b3) b159 (neg2 b25) (neg2 b225)
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  exact u5x5 h.g24.c3291 (neg2 b127) b123 b124 b125 b126

theorem d15452 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b33 : v 33 := u5x0 (d15447 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u9x0 (d15449 v h) (neg2 b33) b79 b26 b27 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b109 : ¬ v 109 := u4x0 (d15232 v h) (neg2 b69) (neg2 b5) (neg2 b6)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b18 : v 18 := u5x3 (d15330 v h) (neg2 b101) b111 b109 b27
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b119 : ¬ v 119 := u3x0 h.g23.c3238 (neg2 b78) b26
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b8 : v 8 := u6x0 (d15451 v h) (neg2 b101) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b265 : v 265 := u11x0 (d15418 v h) b7 (neg2 b80) b195 (neg2 b78) b27 b19 (neg2 b3) b159 (neg2 b25) (neg2 b225)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b267 : ¬ v 267 := u2x1 h.g56.c7512 (neg2 b265)
  have b266 : ¬ v 266 := u2x1 h.g56.c7511 (neg2 b265)
  have b125 : v 125 := u5x3 h.g24.c3291 (neg2 b127) b123 b124 b126
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b156 : v 156 := u16x0 (d15410 v h) b165 b167 b272 (neg2 b125) b269 b266 (neg2 b80) b119 b155 (neg2 b2) b118 b26 b164 b154 (neg2 b5)
  exact u3x3 h.g25.c3479 (neg2 b156) (neg2 b83) b34

theorem d15453 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 77 ∨ v 20 ∨ v 8 ∨ v 78 ∨ ¬ v 33 ∨ v 79 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u3x0 h.g22.c3130 (neg2 b77) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b76 : v 76 := u4x0 (d11400 v h) b73 (neg2 b33) (neg2 b25)
  have b21 : v 21 := u5x1 h.g13.c1500 b20 (neg2 b74) b79 (neg2 b76)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b16 : v 16 := u5x4 h.g12.c1248 b8 b10 b78 b79
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b40 : ¬ v 40 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b33)
  have b75 : ¬ v 75 := u4x2 (d10805 v h) b24 (neg2 b74) b15
  have b30 : v 30 := u5x2 h.g15.c1727 b27 (neg2 b77) b75 b32
  have b38 : v 38 := u5x2 h.g16.c1944 b35 b73 b75 b40
  exact u4x4 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33) (neg2 b38)

theorem d15454 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 4 ∨ v 8 ∨ v 101 ∨ ¬ v 33 ∨ v 79 ∨ v 26 ∨ ¬ v 3 ∨ v 159 ∨ v 154 ∨ v 350 ∨ v 348 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u9x0 (d15449 v h) (neg2 b33) b79 b26 b27 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b77 : v 77 := u8x0 (d15433 v h) b8 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b195 : ¬ v 195 := u3x0 h.g28.c3727 (neg2 b77) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b14 : ¬ v 14 := u8x0 (d15021 v h) (neg2 b77) (neg2 b80) (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b18 : v 18 := u9x0 (d15426 v h) b4 (neg2 b80) b101 b118 b111 b26 b27 b154
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b107 : v 107 := u12x0 (d15453 v h) (neg2 b77) b20 b8 b78 (neg2 b33) b79 (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b156 : v 156 := u8x2 (d12277 v h) (neg2 b80) b120 b119 b155 b154 b26 b118
  have b74 : ¬ v 74 := u13x0 (d15101 v h) b235 b161 b197 b125 b198 b162 b126 b123 b159 b195 b20 b19
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b47 : v 47 := u5x2 h.g43.c5931 b23 b127 (neg2 b216) b235
  have b13 : v 13 := u6x4 (d11343 v h) (neg2 b84) b250 b214 b178 b39
  exact u4x4 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43) (neg2 b47)

theorem d15455 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ v 36 ∨ v 8 ∨ v 78 ∨ ¬ v 33 ∨ v 79 ∨ v 26 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b77 : ¬ v 77 := u3x1 h.g23.c3230 (neg2 b118) b26
  have b40 : v 40 := u5x4 h.g17.c2034 b36 (neg2 b81) b78 b79
  have b16 : v 16 := u5x4 h.g11.c1194 b8 b77 b78 b79
  exact u4x4 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b33) (neg2 b40)

theorem d15456 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 8 ∨ v 101 ∨ ¬ v 33 ∨ v 79 ∨ v 26 ∨ ¬ v 3 ∨ v 159 ∨ v 154 ∨ v 350 ∨ v 348 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u9x0 (d15449 v h) (neg2 b33) b79 b26 b27 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b20 : v 20 := u16x0 (d15454 v h) b4 b8 b101 (neg2 b33) b79 b26 (neg2 b3) b159 b154 b350 b348 (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b118 : ¬ v 118 := u8x0 (d15455 v h) b36 b8 b78 (neg2 b33) b79 b26 (neg2 b3)
  have b18 : v 18 := u9x0 (d15426 v h) b4 (neg2 b80) b101 b118 b111 b26 b27 b154
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b84 : ¬ v 84 := u3x1 h.g22.c3188 (neg2 b112) b36
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d15457 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 8 ∨ v 101 ∨ ¬ v 33 ∨ v 79 ∨ v 26 ∨ ¬ v 3 ∨ v 159 ∨ v 154 ∨ v 350 ∨ v 189 ∨ v 348 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b2 : ¬ v 2 := u15x0 (d15456 v h) b8 b101 (neg2 b33) b79 b26 (neg2 b3) b159 b154 b350 b348 (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u9x0 (d15449 v h) (neg2 b33) b79 b26 b27 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17)
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b77 : v 77 := u8x0 (d15433 v h) b8 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b4 : v 4 := u16x1 (d15454 v h) b20 b8 b101 (neg2 b33) b79 b26 (neg2 b3) b159 b154 b350 b348 (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 h.g31.c3959 (neg2 b77) b27
  have b123 : ¬ v 123 := u3x0 h.g23.c3263 (neg2 b77) b27
  have b107 : v 107 := u12x0 (d15453 v h) (neg2 b77) b20 b8 b78 (neg2 b33) b79 (neg2 b3) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b34 : ¬ v 34 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x3 h.g38.c4831 b27 b35 b168 b59
  exact u5x5 h.g35.c4456 b18 b127 (neg2 b158) b199 b235

theorem d15458 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 275 ∨ v 2 ∨ v 8 ∨ v 101 ∨ ¬ v 33 ∨ v 79 ∨ v 26 ∨ v 27 ∨ ¬ v 3 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 189 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : v 80 := u9x0 (d15449 v h) (neg2 b33) b79 b26 b27 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u21x0 (d15445 v h) (neg2 b7) (neg2 b275) b2 (neg2 b20) (neg2 b80) b101 b79 b26 b27 (neg2 b3) b378 b322 b350 b376 b348 b320 b85 (neg2 b5) (neg2 b6) (neg2 b17)
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b321 : v 321 := u4x2 h.g50.c6942 (neg2 b86) b320 b322
  have b34 : ¬ v 34 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33)
  have b212 : v 212 := u2x1 h.g50.c6926 (neg2 b321)
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  exact u5x5 h.g41.c5525 b12 b122 b46 (neg2 b212) b230

theorem d15459 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u5x0 (d15452 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b33 : v 33 := u5x0 (d15447 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b2 : ¬ v 2 := u15x0 (d15456 v h) b8 b101 (neg2 b33) b79 b26 (neg2 b3) b159 b154 b350 b348 (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b20 : v 20 := u16x0 (d15457 v h) b8 b101 (neg2 b33) b79 b26 (neg2 b3) b159 b154 b350 b189 b348 (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)
  have b7 : ¬ v 7 := u22x0 (d15458 v h) (neg2 b20) (neg2 b275) b2 b8 b101 (neg2 b33) b79 b26 b27 (neg2 b3) b378 b322 b350 b189 b376 b348 b320 b85 (neg2 b5) (neg2 b6) (neg2 b17)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b59 : v 59 := u5x4 h.g37.c4774 b27 b132 b168 b204
  have b10 : v 10 := u5x1 h.g12.c1248 b8 b78 b79 b16
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  exact u5x5 h.g41.c5343 b29 b132 b168 b204 b61

theorem d15460 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b25 : v 25 := u4x0 (d14974 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b26 : ¬ v 26 := u5x0 (d15334 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15407 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b33 : v 33 := u5x0 (d15447 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b80 : v 80 := u9x0 (d15449 v h) (neg2 b33) b79 b26 b27 (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b17)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b101 : ¬ v 101 := u5x0 (d15452 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b8 : v 8 := u5x0 (d15459 v h) (neg2 b3) (neg2 b5) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b76 : ¬ v 76 := u3x1 h.g22.c3187 (neg2 b112) b20
  have b84 : ¬ v 84 := u3x1 h.g22.c3188 (neg2 b112) b36
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b123 : ¬ v 123 := u3x0 h.g23.c3262 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b24 : v 24 := u5x4 h.g13.c1465 b20 (neg2 b73) b78 b79
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  have b74 : ¬ v 74 := u13x0 (d15101 v h) b235 b161 b197 b125 b198 b162 b126 b123 b159 b195 b20 b19
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b77 : v 77 := u5x1 h.g16.c2007 b36 b78 b79 b40
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b160 : ¬ v 160 := u3x0 h.g26.c3504 (neg2 b82) b35
  have b196 : ¬ v 196 := u3x0 h.g28.c3736 (neg2 b82) b35
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  exact u11x11 (d12811 v h) (neg2 b77) b23 b39 (neg2 b75) b27 b19 b196 b198 b234 b160 b162

theorem d15464 (v : Nat → Prop) (h : Inputs v) : v 307 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b307 : ¬ v 307 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : ¬ v 3 := u4x0 (d15460 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b275 : v 275 := u4x2 (d14555 v h) (neg2 b225) b307 b3
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b2 : v 2 := u3x2 h.g46.c6547 (neg2 b275) (neg2 b194)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  exact u4x4 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4) (neg2 b6)

theorem d15465 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b41 : ¬ v 41 := u4x0 (d15208 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u4x0 (d15460 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b307 : v 307 := u4x0 (d15464 v h) (neg2 b5) (neg2 b6) (neg2 b225)
  have b4 : v 4 := u3x2 h.g48.c6812 (neg2 b307) (neg2 b194)
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  exact u4x4 (d8250 v h) b1 (neg2 b225) b275 b274

theorem d15466 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g31.c3918 (neg2 b224) (neg2 b84) b33

theorem d15467 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 20 ∨ v 78 ∨ ¬ v 74 ∨ ¬ v 69 ∨ v 8 ∨ v 77 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  exact u4x4 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d15468 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 79 ∨ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  exact u3x3 h.g30.c3902 (neg2 b222) (neg2 b82) b33

theorem d15469 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 20 ∨ v 80 ∨ v 78 ∨ v 8 ∨ v 77 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b44 : v 44 := u7x1 (d15077 v h) b78 b80 b77 b8 (neg2 b3) (neg2 b41)
  exact u4x4 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d15470 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 74 ∨ ¬ v 69 ∨ v 8 ∨ v 25 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b78 : ¬ v 78 := u5x0 (d15466 v h) (neg2 b79) b25 b33 (neg2 b225)
  have b80 : ¬ v 80 := u5x0 (d15468 v h) (neg2 b79) b25 b33 (neg2 b225)
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b20 : v 20 := u9x1 (d15467 v h) b80 b78 (neg2 b74) (neg2 b69) b8 b77 (neg2 b3) (neg2 b17)
  have b41 : ¬ v 41 := u8x0 (d15469 v h) (neg2 b20) b80 b78 b8 b77 (neg2 b3) (neg2 b17)
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d15471 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 12 ∨ v 80 ∨ v 79 ∨ v 77 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  exact u7x7 (d14936 v h) b79 b46 b22 (neg2 b41) b80 b77 (neg2 b17)

end Cached8101.EightSquare
