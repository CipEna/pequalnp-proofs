import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup31

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d17735 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 34 ∨ ¬ v 5 ∨ v 75 ∨ v 41 ∨ v 161 ∨ v 197 ∨ ¬ v 116 ∨ v 76 ∨ v 6 ∨ ¬ v 101 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b43 : v 43 := u14x0 (d17734 v h) b58 b34 (neg2 b5) b75 b162 b41 b161 b76 b6 (neg2 b101) b17 (neg2 b3) b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b199 : v 199 := u5x3 h.g35.c4521 b18 b34 b42 b58
  have b50 : v 50 := u5x3 h.g35.c4527 b18 b34 b42 b58
  have b90 : ¬ v 90 := u5x3 (d10792 v h) (neg2 b101) (neg2 b50) b18 (neg2 b5)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  have b198 : v 198 := u6x4 (d17227 v h) b6 (neg2 b69) b196 (neg2 b199) b197
  have b49 : ¬ v 49 := u4x2 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b54)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  exact u3x3 h.g23.c3223 (neg2 b116) (neg2 b92) b49

theorem d17736 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 5 ∨ v 75 ∨ v 41 ∨ ¬ v 30 ∨ v 78 ∨ v 161 ∨ v 197 ∨ v 80 ∨ v 153 ∨ ¬ v 116 ∨ v 77 ∨ v 76 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b58 : v 58 := u14x0 (d17735 v h) b34 (neg2 b5) b75 b41 b161 b197 (neg2 b116) b76 b6 (neg2 b101) b17 (neg2 b3) b18
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b57 : ¬ v 57 := u7x2 (d17677 v h) b75 b59 b76 b6 b73 (neg2 b3)
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b11 : ¬ v 11 := u4x1 h.g2.c179 (neg2 b2) (neg2 b58) (neg2 b62)
  have b26 : ¬ v 26 := u4x0 h.g7.c599 (neg2 b30) (neg2 b58) (neg2 b62)
  have b4 : ¬ v 4 := u4x0 h.g4.c347 (neg2 b12) (neg2 b58) (neg2 b62)
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b230 : ¬ v 230 := u5x2 (d16901 v h) b94 b226 b228 b229
  have b60 : v 60 := u5x0 h.g21.c2983 b77 b78 (neg2 b95) b80
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b36 : ¬ v 36 := u4x0 h.g8.c692 (neg2 b38) (neg2 b60) (neg2 b62)
  have b8 : ¬ v 8 := u4x0 h.g4.c356 (neg2 b12) (neg2 b60) (neg2 b62)
  exact u5x5 h.g38.c4989 b8 b36 b158 b194 b230

theorem d17737 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 41 ∨ v 27 ∨ v 153 ∨ v 25 ∨ v 76 ∨ v 118 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : v 5 := u11x0 (d17733 v h) b75 b41 b27 b25 b76 b6 (neg2 b79) b17 (neg2 b3) b18
  have b34 : v 34 := u18x0 (d17736 v h) (neg2 b5) b75 b41 (neg2 b30) b78 b161 b197 b80 b153 (neg2 b116) b77 b76 b189 (neg2 b79) b17 (neg2 b3) b18
  have b26 : ¬ v 26 := u7x5 (d9148 v h) (neg2 b30) b189 (neg2 b34) b225 b153 (neg2 b2)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b121 : v 121 := u8x2 (d17661 v h) b26 b157 b118 (neg2 b74) b154 (neg2 b79) b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b58 : v 58 := u12x0 (d17722 v h) b158 (neg2 b121) b228 b35 (neg2 b5) b41 (neg2 b116) b6 (neg2 b101) b17 b18
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b62 : ¬ v 62 := u6x5 (d16682 v h) (neg2 b58) (neg2 b34) b189 b153 (neg2 b2)
  exact u5x5 h.g21.c2917 b59 b73 b62 b75 b76

theorem d17738 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b25 : ¬ v 25 := u8x0 (d17707 v h) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b27 : ¬ v 27 := u8x0 (d17725 v h) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b41 : ¬ v 41 := u8x0 (d17732 v h) b76 b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b75 : v 75 := u12x0 (d17737 v h) b41 b27 b153 b25 b76 b118 b189 (neg2 b79) b17 (neg2 b3) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b160 : v 160 := u6x5 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162
  have b19 : v 19 := u7x0 (d17724 v h) (neg2 b163) (neg2 b75) b162 b6 (neg2 b74) (neg2 b69)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b47 : v 47 := u5x3 h.g17.c2156 b41 b45 (neg2 b86) b68
  have b67 : v 67 := u5x3 h.g17.c2150 b41 b45 (neg2 b86) b68
  have b5 : v 5 := u10x0 (d17700 v h) (neg2 b47) (neg2 b43) (neg2 b19) b68 b153 (neg2 b21) b33 b189 (neg2 b106)
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  exact u4x4 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19) (neg2 b20)

theorem d17739 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 41 ∨ v 153 ∨ v 190 ∨ v 226 ∨ ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 76 ∨ v 118 ∨ v 6 ∨ v 189 ∨ v 154 ∨ v 70 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b122 : v 122 := u5x1 h.g36.c4709 b6 b43 b194 b230
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b162 : v 162 := u6x4 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b160
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b19 : v 19 := u3x2 h.g26.c3518 (neg2 b162) (neg2 b76)
  exact u8x8 (d16389 v h) (neg2 b76) b34 b72 b70 b17 (neg2 b74) (neg2 b35) (neg2 b19)

theorem d17741 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 ∨ v 75 ∨ ¬ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b32 : v 32 := u5x4 h.g15.c1703 b27 b73 b30 (neg2 b79)
  have b48 : v 48 := u5x4 h.g18.c2269 b43 b73 b46 b75
  exact u4x4 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41) (neg2 b48)

theorem d17742 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 25 ∨ v 75 ∨ v 6 ∨ ¬ v 69 ∨ ¬ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b12 : ¬ v 12 := u9x0 (d17741 v h) b43 b27 (neg2 b41) (neg2 b25) b75 (neg2 b79) b73 (neg2 b3)
  have b16 : v 16 := u5x4 h.g11.c1158 b6 (neg2 b69) b12 b75
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b30 : v 30 := u5x2 h.g15.c1703 b27 b73 (neg2 b79) b32
  have b46 : v 46 := u5x2 h.g18.c2269 b43 b73 b75 b48
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d17743 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 5 ∨ v 27 ∨ ¬ v 76 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  exact u6x6 (d17454 v h) b19 b198 b5 b27 (neg2 b76) (neg2 b79)

theorem d17744 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 43 ∨ v 27 ∨ v 42 ∨ v 153 ∨ ¬ v 21 ∨ ¬ v 83 ∨ ¬ v 26 ∨ v 75 ∨ ¬ v 76 ∨ v 33 ∨ v 6 ∨ v 189 ∨ ¬ v 106 ∨ ¬ v 69 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 73 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b19 : v 19 := u5x0 (d17743 v h) b5 b27 (neg2 b76) (neg2 b79)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b40 : v 40 := u5x4 h.g15.c1821 b33 b37 b66 (neg2 b83)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b48 : ¬ v 48 := u4x3 h.g7.c634 (neg2 b35) (neg2 b40) (neg2 b43)
  have b24 : ¬ v 24 := u4x1 h.g4.c410 (neg2 b19) (neg2 b35) (neg2 b40)
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b56 : v 56 := u5x3 h.g44.c6259 b24 b127 b48 b235
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b32 : v 32 := u5x4 h.g15.c1703 b27 b73 b30 (neg2 b79)
  exact u4x4 h.g6.c573 (neg2 b26) (neg2 b32) (neg2 b50) (neg2 b56)

theorem d17745 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 71 ∨ v 34 ∨ ¬ v 35 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 83 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : v 37 := u5x1 h.g16.c1900 b34 b70 (neg2 b83) b72
  have b45 : v 45 := u5x1 h.g17.c2222 b42 b70 b71 b72
  exact u4x4 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43) (neg2 b45)

theorem d17746 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 43 ∨ v 197 ∨ v 233 ∨ v 42 ∨ v 4 ∨ ¬ v 25 ∨ ¬ v 83 ∨ ¬ v 26 ∨ v 193 ∨ v 157 ∨ v 121 ∨ v 229 ∨ v 118 ∨ v 6 ∨ v 154 ∨ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b127 : ¬ v 127 := u5x1 h.g37.c4718 b6 b158 b194 b230
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b72 : v 72 := u8x0 (d17745 v h) b71 b34 (neg2 b35) (neg2 b43) b42 (neg2 b83) b70
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b199 : v 199 := u8x2 (d15844 v h) b42 b234 (neg2 b26) b18 b127 b233 (neg2 b25)
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b196 : v 196 := u6x2 (d17227 v h) b6 (neg2 b69) (neg2 b199) b198 b197
  have b90 : ¬ v 90 := u5x3 (d10792 v h) (neg2 b101) (neg2 b50) b18 (neg2 b5)
  exact u2x2 h.g28.c3731 (neg2 b196) b90

theorem d17747 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 190 ∨ v 226 ∨ ¬ v 83 ∨ v 193 ∨ v 157 ∨ v 229 ∨ v 6 ∨ ¬ v 74 ∨ v 154 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  exact u5x5 h.g37.c4745 b6 b35 b158 b194 b230

theorem d17748 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : v 76 := u7x0 (d17738 v h) b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b26 : v 26 := u8x0 (d17661 v h) b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b27 : ¬ v 27 := u15x0 (d17739 v h) (neg2 b41) b153 b190 b226 (neg2 b25) (neg2 b26) (neg2 b76) b118 b6 b189 b154 b70 b17 b18
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b43 : v 43 := u10x0 (d17742 v h) b27 (neg2 b41) (neg2 b25) b75 b6 (neg2 b69) (neg2 b79) b73 (neg2 b3)
  have b5 : v 5 := u19x0 (d17744 v h) (neg2 b43) b27 b42 b153 (neg2 b21) (neg2 b83) (neg2 b26) b75 (neg2 b76) b33 b6 b189 (neg2 b106) (neg2 b69) (neg2 b2) (neg2 b79) b73 b18
  have b35 : ¬ v 35 := u19x0 (d17746 v h) (neg2 b5) (neg2 b43) b197 b233 b42 b4 (neg2 b25) (neg2 b83) (neg2 b26) b193 b157 b121 b229 b118 b6 b154 b70 b18
  have b34 : v 34 := u12x0 (d17747 v h) b35 b190 b226 (neg2 b83) b193 b157 b229 b6 (neg2 b74) b154 b18
  have b30 : ¬ v 30 := u7x0 (d9148 v h) b189 (neg2 b34) b225 b153 (neg2 b26) (neg2 b2)
  have b32 : v 32 := u5x4 h.g15.c1703 b27 b73 b30 (neg2 b79)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d17749 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 34 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 76 ∨ v 6 ∨ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b19 : v 19 := u3x2 h.g26.c3518 (neg2 b162) (neg2 b76)
  exact u7x7 (d15821 v h) b71 b34 (neg2 b35) (neg2 b19) b18 b72 b70

theorem d17750 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 71 ∨ v 158 ∨ v 41 ∨ v 153 ∨ v 190 ∨ v 226 ∨ ¬ v 26 ∨ ¬ v 76 ∨ v 6 ∨ v 189 ∨ v 70 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b162 : ¬ v 162 := u8x0 (d17749 v h) b34 (neg2 b35) b71 (neg2 b76) b6 b70 b18
  have b160 : v 160 := u6x5 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b68 : v 68 := u7x0 (d8699 v h) b67 b66 b41 b17 (neg2 b43) (neg2 b19)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b72 : v 72 := u8x2 (d16389 v h) (neg2 b76) b34 b70 b17 (neg2 b74) (neg2 b35) (neg2 b19)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b10 : v 10 := u5x0 h.g40.c5233 b37 b158 b194 b230
  have b12 : v 12 := u5x2 h.g10.c1130 b6 b73 b75 (neg2 b72)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d17751 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 27 ∨ ¬ v 163 ∨ v 41 ∨ ¬ v 26 ∨ ¬ v 76 ∨ v 33 ∨ v 6 ∨ v 189 ∨ ¬ v 106 ∨ ¬ v 69 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b19 : v 19 := u5x0 (d17743 v h) b5 b27 (neg2 b76) (neg2 b79)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b32 : v 32 := u5x4 h.g15.c1703 b27 b73 b30 (neg2 b79)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b256 : v 256 := u4x0 (d17055 v h) (neg2 b68) b359 b358
  exact u4x4 (d16909 v h) b274 b275 (neg2 b256) b15

theorem d17752 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ v 197 ∨ v 233 ∨ ¬ v 163 ∨ v 71 ∨ v 161 ∨ v 4 ∨ ¬ v 25 ∨ ¬ v 83 ∨ ¬ v 26 ∨ ¬ v 76 ∨ v 118 ∨ v 6 ∨ v 154 ∨ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b162 : ¬ v 162 := u8x0 (d17749 v h) b34 (neg2 b35) b71 (neg2 b76) b6 b70 b18
  have b160 : v 160 := u6x5 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  exact u19x19 (d17746 v h) (neg2 b35) (neg2 b5) (neg2 b43) b197 b233 b42 b4 (neg2 b25) (neg2 b83) (neg2 b26) b193 b157 b121 b229 b118 b6 b154 b70 b18

theorem d17753 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b76 : v 76 := u7x0 (d17738 v h) b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b26 : v 26 := u8x0 (d17661 v h) b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b41 : ¬ v 41 := u7x0 (d17748 v h) b33 b189 (neg2 b79) b17 (neg2 b3) b18
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b27 : ¬ v 27 := u14x0 (d17750 v h) b71 b158 b41 b153 b190 b226 (neg2 b26) (neg2 b76) b6 b189 b70 b17 b18
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b5 : v 5 := u14x0 (d17751 v h) b27 (neg2 b163) b41 (neg2 b26) (neg2 b76) b33 b6 b189 (neg2 b106) (neg2 b69) (neg2 b2) (neg2 b79) b17
  have b35 : ¬ v 35 := u17x0 (d17752 v h) (neg2 b5) b197 b233 (neg2 b163) b71 b161 b4 (neg2 b25) (neg2 b83) (neg2 b26) (neg2 b76) b118 b6 b154 b70 b18
  have b34 : v 34 := u12x0 (d17747 v h) b35 b190 b226 (neg2 b83) b193 b157 b229 b6 (neg2 b74) b154 b18
  have b30 : ¬ v 30 := u7x0 (d9148 v h) b189 (neg2 b34) b225 b153 (neg2 b26) (neg2 b2)
  have b32 : v 32 := u5x4 h.g15.c1703 b27 b73 b30 (neg2 b79)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d17754 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 37 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 84 ∨ v 76 ∨ ¬ v 33 ∨ v 6 ∨ v 70 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : v 71 := u5x3 h.g16.c1898 b34 b37 b70 (neg2 b84)
  have b39 : v 39 := u5x3 h.g16.c1904 b34 b37 b70 (neg2 b84)
  have b12 : v 12 := u5x2 h.g10.c1132 b6 b73 (neg2 b71) b76
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d17755 (v : Nat → Prop) (h : Inputs v) : v 121 ∨ v 118 ∨ v 196 ∨ v 233 ∨ v 197 ∨ v 26 ∨ v 120 ∨ v 43 ∨ v 127 ∨ v 6 ∨ ¬ v 74 ∨ v 154 ∨ ¬ v 69 ∨ ¬ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : ¬ v 121 := fun z => rejected (Or.inl z)
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b157 : v 157 := u8x1 (d17661 v h) b26 b121 b118 (neg2 b74) b154 (neg2 b79) b18
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  exact u5x5 h.g35.c4456 b18 b127 (neg2 b158) b199 b235

theorem d17756 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 161 ∨ v 156 ∨ v 160 ∨ v 6 ∨ ¬ v 74 ∨ v 154 ∨ ¬ v 69 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b163 : ¬ v 163 := u6x2 (d17171 v h) b6 (neg2 b69) b161 b162 b160
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  exact u3x3 (d17360 v h) b17 b266 b267

theorem d17757 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 5 ∨ ¬ v 41 ∨ ¬ v 27 ∨ v 76 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b33 : v 33 := u6x0 (d17753 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b75 : v 75 := u7x1 (d16839 v h) b43 b6 b76 (neg2 b69) (neg2 b41) b73
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b34 : v 34 := u11x0 (d17754 v h) b37 b43 (neg2 b41) (neg2 b84) b76 (neg2 b33) b6 b70 b73 (neg2 b3)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b88 : v 88 := u10x0 (d17756 v h) b161 b156 b160 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  exact u15x15 (d17755 v h) b121 b118 b196 b233 b197 b26 b120 b43 b127 b6 (neg2 b74) b154 (neg2 b69) (neg2 b79) b18

theorem d17758 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 41 ∨ ¬ v 27 ∨ v 76 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b33 : v 33 := u6x0 (d17753 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b153 : v 153 := u10x0 (d17757 v h) b5 (neg2 b41) (neg2 b27) b76 b189 (neg2 b79) b17 (neg2 b3) b18
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b49 : v 49 := u4x3 (d8008 v h) (neg2 b153) b17 b235
  have b75 : v 75 := u6x4 (d14793 v h) (neg2 b49) (neg2 b41) b73 b76 (neg2 b33)
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  exact u6x6 (d16890 v h) (neg2 b74) b18 b157 b156 (neg2 b158) b154

theorem d17759 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 35 ∨ v 76 ∨ ¬ v 33 ∨ v 6 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : ¬ v 38 := u6x1 (d14798 v h) b6 b76 b75 (neg2 b33) b73
  exact u5x5 h.g16.c1942 b35 b73 b38 b75 b76

theorem d17760 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 5 ∨ ¬ v 27 ∨ v 76 ∨ ¬ v 33 ∨ v 6 ∨ v 189 ∨ ¬ v 74 ∨ ¬ v 69 ∨ ¬ v 79 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b35 : ¬ v 35 := u8x0 (d17711 v h) (neg2 b5) (neg2 b27) b68 b153 b25 b189 (neg2 b79)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b75 : v 75 := u6x0 (d17759 v h) b35 b76 (neg2 b33) b6 b73
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b19 : v 19 := u8x0 (d17719 v h) b162 b198 (neg2 b75) b6 (neg2 b74) (neg2 b69) b17
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  exact u7x7 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20) b7

theorem d17761 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 27 ∨ v 76 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b33 : v 33 := u6x0 (d17753 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b153 : v 153 := u11x0 (d17760 v h) (neg2 b5) (neg2 b27) b76 (neg2 b33) b6 b189 (neg2 b74) (neg2 b69) (neg2 b79) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16890 v h) (neg2 b74) b18 b156 (neg2 b158) b154
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b75 : v 75 := u6x0 (d17759 v h) b35 b76 (neg2 b33) b6 b73
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b19 : v 19 := u8x0 (d17719 v h) b162 b198 (neg2 b75) b6 (neg2 b74) (neg2 b69) b17
  exact u4x4 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27) (neg2 b29)

theorem d17762 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 35 ∨ v 41 ∨ v 76 ∨ ¬ v 33 ∨ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b57 : ¬ v 57 := u6x1 (d14788 v h) b6 b76 b75 (neg2 b33) b73
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d17763 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 76 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b33 : v 33 := u6x0 (d17753 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u8x0 (d17761 v h) (neg2 b27) b76 b189 (neg2 b79) b17 (neg2 b3) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b41 : ¬ v 41 := u9x1 (d17758 v h) b5 (neg2 b27) b76 b189 (neg2 b79) b17 (neg2 b3) b18
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b75 : v 75 := u8x0 (d17762 v h) (neg2 b35) b41 b76 (neg2 b33) b6 b73 (neg2 b3)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b19 : v 19 := u7x0 (d17724 v h) (neg2 b163) (neg2 b75) b162 b6 (neg2 b74) (neg2 b69)
  exact u4x4 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27) (neg2 b29)

theorem d17764 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 41 ∨ v 76 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b33 : v 33 := u6x0 (d17753 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b27 : ¬ v 27 := u7x0 (d17763 v h) b76 b189 (neg2 b79) b17 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b57 : ¬ v 57 := u6x1 (d17648 v h) (neg2 b41) (neg2 b3) b80 b77 b78
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b75 : v 75 := u12x0 (d17726 v h) b235 (neg2 b41) b78 b27 b80 b25 b76 b6 (neg2 b69) b17 (neg2 b3)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b35 : v 35 := u6x1 (d16831 v h) b5 b27 b25 (neg2 b33) (neg2 b79)
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b22 : ¬ v 22 := u4x1 h.g4.c387 (neg2 b21) (neg2 b29) (neg2 b30)
  have b248 : v 248 := u18x1 (d17728 v h) b43 (neg2 b29) b5 b230 b235 (neg2 b41) (neg2 b30) b27 b80 (neg2 b84) b25 b76 b6 (neg2 b101) b17 (neg2 b3) b18
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  exact u4x4 (d17297 v h) b93 (neg2 b248) b246 b247

theorem d17765 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 5 ∨ v 235 ∨ ¬ v 41 ∨ v 27 ∨ v 80 ∨ ¬ v 84 ∨ v 25 ∨ v 76 ∨ v 6 ∨ v 189 ∨ v 70 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b75 : v 75 := u12x0 (d17726 v h) b235 (neg2 b41) b78 b27 b80 b25 b76 b6 (neg2 b69) b17 (neg2 b3)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b35 : ¬ v 35 := u16x0 (d17731 v h) (neg2 b5) b235 (neg2 b41) b27 b80 (neg2 b84) b153 b25 b76 b6 b189 b70 b17 (neg2 b3) b18
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b19 : v 19 := u8x0 (d17719 v h) b162 b198 (neg2 b75) b6 (neg2 b74) (neg2 b69) b17
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  exact u7x7 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20) b7

theorem d17766 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 76 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u7x0 (d17763 v h) b76 b189 (neg2 b79) b17 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b33 : v 33 := u6x0 (d17753 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b57 : ¬ v 57 := u6x1 (d17648 v h) (neg2 b41) (neg2 b3) b80 b77 b78
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b75 : v 75 := u12x0 (d17726 v h) b235 (neg2 b41) b78 b27 b80 b25 b76 b6 (neg2 b69) b17 (neg2 b3)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b5 : v 5 := u8x0 (d17764 v h) (neg2 b41) b76 b189 (neg2 b79) b17 (neg2 b3) b18
  have b153 : v 153 := u15x0 (d17765 v h) (neg2 b5) b235 (neg2 b41) b27 b80 (neg2 b84) b25 b76 b6 b189 b70 b17 (neg2 b3) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b342 : ¬ v 342 := u3x0 h.g52.c7101 (neg2 b153) b25
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b272 : v 272 := u4x2 (d17376 v h) b25 b271 b270
  have b252 : v 252 := u5x0 (d17027 v h) (neg2 b79) b341 b342 b343
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b31 : v 31 := u3x2 h.g46.c6526 (neg2 b272) (neg2 b252)
  have b250 : v 250 := u4x3 (d17304 v h) b93 (neg2 b252) b251
  have b28 : v 28 := u6x1 (d17029 v h) (neg2 b240) (neg2 b79) b341 b342 b343
  have b23 : v 23 := u3x2 h.g32.c4082 (neg2 b250) (neg2 b74)
  exact u4x4 h.g4.c385 (neg2 b20) (neg2 b23) (neg2 b28) (neg2 b31)

theorem d17767 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 76 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b33 : v 33 := u6x0 (d17753 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b41 : ¬ v 41 := u7x0 (d17766 v h) b76 b189 (neg2 b79) b17 (neg2 b3) b18
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b27 : ¬ v 27 := u7x0 (d17763 v h) b76 b189 (neg2 b79) b17 (neg2 b3) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b35 : v 35 := u6x1 (d16831 v h) b5 b27 b25 (neg2 b33) (neg2 b79)
  have b75 : v 75 := u11x1 (d17733 v h) b5 b41 b27 b25 b76 b6 (neg2 b79) b17 (neg2 b3) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b160 : v 160 := u10x3 (d17756 v h) b88 b161 b156 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d17768 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 41 ∨ v 76 ∨ ¬ v 33 ∨ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u6x1 (d17759 v h) b75 b76 (neg2 b33) b6 b73
  exact u8x8 (d17762 v h) b75 (neg2 b35) b41 b76 (neg2 b33) b6 b73 (neg2 b3)

theorem d17769 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b33 : v 33 := u6x0 (d17753 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b27 : ¬ v 27 := u7x0 (d17763 v h) b76 b189 (neg2 b79) b17 (neg2 b3) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b41 : ¬ v 41 := u7x0 (d17766 v h) b76 b189 (neg2 b79) b17 (neg2 b3) b18
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b5 : v 5 := u7x0 (d17767 v h) b76 b189 (neg2 b79) b17 (neg2 b3) b18
  have b75 : v 75 := u7x0 (d17768 v h) b41 b76 (neg2 b33) b6 b73 (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b160 : v 160 := u10x3 (d17756 v h) b88 b161 b156 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  exact u7x7 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20) b7

theorem d17771 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 35 ∨ v 226 ∨ ¬ v 25 ∨ ¬ v 83 ∨ v 193 ∨ v 157 ∨ v 229 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 101 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : v 190 := u12x2 (d17747 v h) b34 b35 b226 (neg2 b83) b193 b157 b229 b6 (neg2 b74) b154 b18
  exact u3x3 h.g28.c3692 (neg2 b190) (neg2 b69) b4

theorem d17772 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 33 ∨ ¬ v 101 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b4 : v 4 := u3x2 h.g23.c3228 (neg2 b118) (neg2 b69)
  have b34 : v 34 := u3x2 h.g22.c3098 (neg2 b101) (neg2 b81)
  exact u4x4 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33) (neg2 b34)

theorem d17773 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u6x0 (d17676 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b33 : v 33 := u6x0 (d17753 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b76 : v 76 := u6x0 (d17769 v h) b189 (neg2 b79) b17 (neg2 b3) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b26 : v 26 := u8x0 (d17661 v h) b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b35 : v 35 := u13x1 (d17771 v h) (neg2 b26) b226 (neg2 b25) (neg2 b83) b193 b157 b229 (neg2 b33) b6 (neg2 b101) (neg2 b3) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b162 : ¬ v 162 := u8x0 (d17749 v h) b34 (neg2 b35) b71 (neg2 b76) b6 b70 b18
  have b5 : ¬ v 5 := u17x1 (d17752 v h) (neg2 b35) b197 b233 (neg2 b163) b71 b161 b4 (neg2 b25) (neg2 b83) (neg2 b26) (neg2 b76) b118 b6 b154 b70 b18
  have b160 : v 160 := u6x5 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b19 : v 19 := u5x0 (d17743 v h) b5 b27 (neg2 b76) (neg2 b79)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b72 : v 72 := u8x2 (d16389 v h) (neg2 b76) b34 b70 b17 (neg2 b74) (neg2 b35) (neg2 b19)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b12 : v 12 := u5x2 h.g10.c1130 b6 b73 b75 (neg2 b72)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b10 : v 10 := u5x0 h.g40.c5233 b37 b158 b194 b230
  have b41 : ¬ v 41 := u4x2 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b43)
  have b68 : v 68 := u7x0 (d8699 v h) b67 b66 b41 b17 (neg2 b43) (neg2 b19)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  exact u4x4 (d7890 v h) b75 b11 b5 (neg2 b68)

theorem d17774 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 33 ∨ ¬ v 189 ∨ ¬ v 74 ∨ ¬ v 79 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  exact u6x6 (d17589 v h) (neg2 b74) b187 b115 b33 (neg2 b189) b17

theorem d17775 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 6 ∨ v 76 ∨ ¬ v 189 ∨ ¬ v 74 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : v 25 := u6x0 (d17774 v h) b33 (neg2 b189) (neg2 b74) (neg2 b79) b17
  have b57 : v 57 := u9x4 (d16807 v h) (neg2 b25) (neg2 b189) (neg2 b6) b76 b17 (neg2 b79) (neg2 b3) b33
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b115 : ¬ v 115 := u9x0 (d17592 v h) b27 b76 b33 (neg2 b6) (neg2 b189) (neg2 b79) b17 (neg2 b3)
  have b75 : v 75 := u8x1 (d16652 v h) b76 b59 b27 (neg2 b25) (neg2 b57) b73 (neg2 b79)
  have b187 : v 187 := u6x1 (d17589 v h) (neg2 b74) b115 b33 (neg2 b189) b17
  exact u3x3 h.g28.c3676 (neg2 b187) (neg2 b75) b17

theorem d17776 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 76 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : v 189 := u5x0 (d17773 v h) (neg2 b79) b17 (neg2 b3) b18
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u8x0 (d17775 v h) (neg2 b6) b76 (neg2 b189) (neg2 b74) (neg2 b79) b17 (neg2 b3)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b188 : v 188 := u5x2 (d17219 v h) (neg2 b74) b17 b187 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b5 : v 5 := u5x0 h.g36.c4670 b35 b153 b51 b225
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b57 : ¬ v 57 := u16x0 (d17596 v h) b194 b230 (neg2 b50) (neg2 b49) b80 (neg2 b84) (neg2 b106) (neg2 b101) (neg2 b74) b76 (neg2 b33) (neg2 b6) b158 b73 (neg2 b3)
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b41 : v 41 := u4x0 (d8016 v h) b57 (neg2 b189) b17
  have b8 : ¬ v 8 := u6x2 (d9847 v h) b57 (neg2 b189) (neg2 b168) (neg2 b6) (neg2 b163)
  have b75 : v 75 := u6x4 (d14793 v h) (neg2 b49) (neg2 b41) b73 b76 (neg2 b33)
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  exact u4x4 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36) (neg2 b37)

theorem d17777 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 33 ∨ ¬ v 189 ∨ ¬ v 74 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  exact u6x6 (d17589 v h) (neg2 b74) b187 b115 b33 (neg2 b189) b17

theorem d17778 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 75 ∨ ¬ v 25 ∨ v 6 ∨ v 76 ∨ ¬ v 69 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b57 : v 57 := u9x1 (d17683 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b17 (neg2 b3)
  have b59 : v 59 := u7x1 (d17677 v h) b75 (neg2 b57) b76 b6 b73 (neg2 b3)
  exact u4x4 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57) (neg2 b59)

theorem d17779 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 6 ∨ v 76 ∨ ¬ v 189 ∨ ¬ v 74 ∨ ¬ v 69 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : v 25 := u6x0 (d17774 v h) b33 (neg2 b189) (neg2 b74) (neg2 b79) b17
  have b75 : ¬ v 75 := u5x0 (d17777 v h) b33 (neg2 b189) (neg2 b74) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b27 : ¬ v 27 := u8x0 (d17778 v h) b75 (neg2 b25) b6 b76 (neg2 b69) b17 (neg2 b3)
  exact u5x5 h.g14.c1701 b27 b73 b30 (neg2 b79) b76

theorem d17780 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 6 ∨ v 76 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u7x1 (d17768 v h) b75 b76 (neg2 b33) b6 b73 (neg2 b3)
  exact u6x6 (d14793 v h) (neg2 b49) (neg2 b41) b73 b76 b75 (neg2 b33)

theorem d17781 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 79 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b189 : v 189 := u5x0 (d17773 v h) (neg2 b79) b17 (neg2 b3) b18
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : ¬ v 6 := u6x0 (d17776 v h) b76 (neg2 b79) b17 (neg2 b3) b18
  have b33 : v 33 := u9x0 (d17779 v h) b6 b76 (neg2 b189) (neg2 b74) (neg2 b69) (neg2 b79) b17 (neg2 b3)
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b188 : v 188 := u5x2 (d17219 v h) (neg2 b74) b17 b187 (neg2 b189)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b75 : v 75 := u7x0 (d17780 v h) (neg2 b49) (neg2 b33) b6 b76 b73 (neg2 b3)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b4 : ¬ v 4 := u4x1 h.g3.c309 (neg2 b3) (neg2 b49) (neg2 b50)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b162 : ¬ v 162 := u3x0 h.g26.c3521 (neg2 b92) b51
  have b19 : v 19 := u7x0 (d17724 v h) (neg2 b163) (neg2 b75) b162 b6 (neg2 b74) (neg2 b69)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b66 : v 66 := u5x2 h.g13.c1575 b25 b29 (neg2 b79) b68
  have b26 : v 26 := u5x0 h.g14.c1656 b29 b70 (neg2 b79) b72
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d17782 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 17 ∨ v 18 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b70 : ¬ v 70 := u5x0 (d17606 v h) (neg2 b79) b17 (neg2 b3) b18
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b189 : v 189 := u5x0 (d17773 v h) (neg2 b79) b17 (neg2 b3) b18
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b76 : v 76 := u5x0 (d17781 v h) (neg2 b79) b17 (neg2 b3) b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b187 : v 187 := u5x3 (d17219 v h) (neg2 b74) b17 b188 (neg2 b189)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b25 : v 25 := u3x2 h.g23.c3213 (neg2 b115) (neg2 b79)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b26 : v 26 := u8x0 (d17661 v h) b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18
  have b50 : v 50 := u3x2 h.g23.c3248 (neg2 b120) (neg2 b91)
  exact u4x4 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d17783 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 153 ∨ ¬ v 26 ∨ ¬ v 35 ∨ ¬ v 27 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b40 : ¬ v 40 := u4x3 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d17784 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 30 ∨ ¬ v 26 ∨ v 67 ∨ ¬ v 35 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b32 : ¬ v 32 := u7x0 (d17783 v h) b153 (neg2 b26) (neg2 b35) (neg2 b27) (neg2 b2) b189
  have b29 : v 29 := u5x1 h.g14.c1592 b25 b30 b67 b32
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d17785 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 8 ∨ ¬ v 41 ∨ v 75 ∨ v 25 ∨ ¬ v 6 ∨ v 76 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b49 : v 49 := u4x2 (d8010 v h) b57 (neg2 b153) b17
  have b51 : ¬ v 51 := u6x0 (d17570 v h) (neg2 b8) b25 (neg2 b6) (neg2 b153) (neg2 b3)
  have b54 : ¬ v 54 := u4x3 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d17786 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 153 ∨ v 67 ∨ ¬ v 35 ∨ ¬ v 11 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  exact u9x9 (d17784 v h) b153 b30 (neg2 b26) b67 (neg2 b35) b25 (neg2 b27) (neg2 b2) b189

theorem d17789 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 153 ∨ v 233 ∨ v 67 ∨ ¬ v 35 ∨ ¬ v 11 ∨ v 5 ∨ v 12 ∨ ¬ v 46 ∨ v 93 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 101 ∨ ¬ v 6 ∨ v 189 ∨ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b80 : ¬ v 80 := u5x4 h.g13.c1573 b25 b29 b66 b67
  have b32 : v 32 := u5x4 h.g13.c1574 b25 b29 b66 b67
  have b68 : v 68 := u5x4 h.g13.c1572 b25 b29 b66 b67
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b40 : ¬ v 40 := u4x3 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b24 : ¬ v 24 := u4x3 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20)
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b56 : v 56 := u5x3 h.g44.c6259 b24 b127 b48 b235
  exact u4x4 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50) (neg2 b56)

theorem d17790 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 115 ∨ v 5 ∨ ¬ v 41 ∨ v 75 ∨ ¬ v 20 ∨ ¬ v 27 ∨ ¬ v 101 ∨ ¬ v 6 ∨ v 76 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b29 : v 29 := u18x0 (d17789 v h) b153 b233 b67 (neg2 b35) (neg2 b11) b5 b12 (neg2 b46) b93 (neg2 b20) b25 (neg2 b27) (neg2 b101) (neg2 b6) b189 b79 b18
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b68 : v 68 := u8x3 (d12482 v h) (neg2 b35) (neg2 b3) (neg2 b29) (neg2 b6) b67 b66 (neg2 b27)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b194 : ¬ v 194 := u5x3 h.g35.c4468 b18 b127 b42 b235
  have b61 : v 61 := u5x4 h.g40.c5253 b10 b37 b45 b194
  have b59 : ¬ v 59 := u4x2 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b61)
  have b62 : ¬ v 62 := u4x3 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61)
  exact u5x5 h.g21.c2917 b59 b73 b62 b75 b76

theorem d17791 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 5 ∨ ¬ v 41 ∨ v 75 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : v 153 := u14x0 (d17790 v h) (neg2 b115) b5 (neg2 b41) b75 (neg2 b20) (neg2 b27) (neg2 b101) (neg2 b6) b76 b189 b17 (neg2 b3) b18
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b8 : ¬ v 8 := u9x1 (d17785 v h) (neg2 b153) (neg2 b41) b75 b25 (neg2 b6) b76 b17 (neg2 b3)
  have b80 : ¬ v 80 := u3x1 h.g25.c3453 (neg2 b152) b25
  exact u5x5 h.g11.c1237 b8 (neg2 b69) b12 b79 b80

theorem d17793 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 68 ∨ ¬ v 35 ∨ v 66 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  exact u8x8 (d12482 v h) (neg2 b35) (neg2 b3) (neg2 b29) b68 (neg2 b6) b67 b66 (neg2 b27)

theorem d17794 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 41 ∨ v 75 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b115 : ¬ v 115 := u13x0 (d17791 v h) b5 (neg2 b41) b75 (neg2 b27) (neg2 b74) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b153 : ¬ v 153 := u9x0 (d17785 v h) (neg2 b8) (neg2 b41) b75 b25 (neg2 b6) b76 b17 (neg2 b3)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b67 : v 67 := u7x0 (d17793 v h) b68 (neg2 b35) b66 (neg2 b27) (neg2 b6) (neg2 b3)
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d17795 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 67 ∨ ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 27 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b29 : ¬ v 29 := u6x0 (d17710 v h) (neg2 b35) (neg2 b5) (neg2 b27) b153 b189
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b40 : ¬ v 40 := u4x3 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d17796 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 41 ∨ v 75 ∨ ¬ v 78 ∨ ¬ v 27 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : v 153 := u8x0 (d17795 v h) b67 (neg2 b35) (neg2 b5) (neg2 b78) b25 (neg2 b27) b189
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b8 : ¬ v 8 := u9x1 (d17785 v h) (neg2 b153) (neg2 b41) b75 b25 (neg2 b6) b76 b17 (neg2 b3)
  have b80 : ¬ v 80 := u3x1 h.g25.c3453 (neg2 b152) b25
  exact u5x5 h.g11.c1237 b8 (neg2 b69) b12 b79 b80

theorem d17797 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 41 ∨ v 75 ∨ ¬ v 78 ∨ ¬ v 27 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u16x0 (d17796 v h) (neg2 b35) (neg2 b5) (neg2 b41) b75 (neg2 b78) (neg2 b27) (neg2 b69) (neg2 b74) (neg2 b6) b76 b33 b189 b79 b17 (neg2 b3)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b153 : ¬ v 153 := u9x0 (d17785 v h) (neg2 b8) (neg2 b41) b75 b25 (neg2 b6) b76 b17 (neg2 b3)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d17798 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 36 ∨ ¬ v 8 ∨ ¬ v 115 ∨ ¬ v 38 ∨ ¬ v 5 ∨ ¬ v 46 ∨ v 57 ∨ v 75 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 76 ∨ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u5x4 h.g14.c1582 b25 b29 (neg2 b78) b67
  have b68 : v 68 := u5x4 h.g14.c1581 b25 b29 (neg2 b78) b67
  have b59 : ¬ v 59 := u7x0 (d14861 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b239 : ¬ v 239 := u3x0 h.g32.c4013 (neg2 b68) b7
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  have b60 : ¬ v 60 := u4x2 h.g8.c692 (neg2 b36) (neg2 b38) (neg2 b62)
  have b204 : v 204 := u5x3 h.g36.c4600 b26 b34 b42 b240
  have b50 : v 50 := u5x3 h.g36.c4552 b26 b132 b42 b240
  have b168 : ¬ v 168 := u4x3 (d9126 v h) b60 b57 (neg2 b204)
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  exact u5x5 h.g42.c5672 b30 b132 b168 b54 b240

theorem d17799 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 153 ∨ ¬ v 115 ∨ ¬ v 38 ∨ ¬ v 5 ∨ ¬ v 46 ∨ v 57 ∨ v 75 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 2 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 189 ∨ v 79 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b29 : v 29 := u17x0 (d17798 v h) (neg2 b36) (neg2 b8) (neg2 b115) (neg2 b38) (neg2 b5) (neg2 b46) b57 b75 (neg2 b78) b25 (neg2 b27) (neg2 b2) (neg2 b6) b76 b79 b73
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b21 : ¬ v 21 := u7x2 (d9533 v h) b225 b9 b189 b153 (neg2 b20) b7
  have b68 : v 68 := u5x4 h.g12.c1337 b17 b21 (neg2 b74) b67
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b239 : ¬ v 239 := u3x0 h.g32.c4013 (neg2 b68) b7
  have b11 : v 11 := u4x3 (d7917 v h) b79 b7 (neg2 b68)
  have b40 : ¬ v 40 := u4x3 h.g5.c414 (neg2 b20) (neg2 b24) (neg2 b36)
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b50 : v 50 := u5x3 h.g36.c4552 b26 b132 b42 b240
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b48 : ¬ v 48 := u4x3 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46)
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  exact u5x5 h.g45.c6340 b32 b132 b48 b56 b240

theorem d17800 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 37 ∨ ¬ v 29 ∨ ¬ v 80 ∨ v 8 ∨ ¬ v 83 ∨ v 165 ∨ v 57 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b168 : ¬ v 168 := u6x2 (d17181 v h) b8 (neg2 b69) b167 b165 b166
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  exact u4x4 (d8022 v h) b168 b204 b25 b57

theorem d17801 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 115 ∨ ¬ v 38 ∨ ¬ v 5 ∨ v 12 ∨ v 165 ∨ ¬ v 46 ∨ v 57 ∨ v 75 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 189 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b8 : ¬ v 8 := u19x0 (d17799 v h) b153 (neg2 b115) (neg2 b38) (neg2 b5) (neg2 b46) b57 b75 (neg2 b20) (neg2 b78) b25 (neg2 b27) (neg2 b2) (neg2 b74) (neg2 b6) b76 b189 b79 b17
  have b80 : v 80 := u5x4 h.g11.c1237 b8 (neg2 b69) b12 b79
  have b70 : ¬ v 70 := u3x1 h.g22.c3170 (neg2 b110) b8
  have b16 : v 16 := u5x4 h.g11.c1239 b8 (neg2 b69) b12 b79
  have b72 : ¬ v 72 := u5x4 h.g11.c1238 b8 (neg2 b69) b12 b79
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b21 : ¬ v 21 := u12x0 (d17800 v h) (neg2 b37) (neg2 b29) (neg2 b80) b8 (neg2 b83) b165 b57 (neg2 b20) (neg2 b78) b25 (neg2 b69)
  have b23 : v 23 := u5x3 h.g12.c1415 b18 b21 b70 b72
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b39 : ¬ v 39 := u4x2 h.g5.c420 (neg2 b23) (neg2 b24) (neg2 b40)
  have b36 : ¬ v 36 := u4x2 h.g5.c414 (neg2 b20) (neg2 b24) (neg2 b40)
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  exact u4x4 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20) (neg2 b23)

theorem d17802 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 41 ∨ v 75 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b5 : v 5 := u12x0 (d17794 v h) (neg2 b41) b75 (neg2 b27) (neg2 b74) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u15x0 (d17797 v h) (neg2 b5) (neg2 b41) b75 (neg2 b78) (neg2 b27) (neg2 b69) (neg2 b74) (neg2 b6) b76 b33 b189 b79 b17 (neg2 b3)
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : v 153 := u18x0 (d17801 v h) (neg2 b115) (neg2 b38) (neg2 b5) b12 b165 (neg2 b46) b57 b75 b25 (neg2 b27) (neg2 b74) (neg2 b6) b76 b189 b79 b17 b18
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b8 : ¬ v 8 := u9x1 (d17785 v h) (neg2 b153) (neg2 b41) b75 b25 (neg2 b6) b76 b17 (neg2 b3)
  have b80 : ¬ v 80 := u3x1 h.g25.c3453 (neg2 b152) b25
  exact u5x5 h.g11.c1237 b8 (neg2 b69) b12 b79 b80

theorem d17803 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 75 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b5 : v 5 := u12x0 (d17794 v h) (neg2 b41) b75 (neg2 b27) (neg2 b74) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u15x0 (d17797 v h) (neg2 b5) (neg2 b41) b75 (neg2 b78) (neg2 b27) (neg2 b69) (neg2 b74) (neg2 b6) b76 b33 b189 b79 b17 (neg2 b3)
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b115 : ¬ v 115 := u12x0 (d17802 v h) (neg2 b41) b75 (neg2 b27) (neg2 b74) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b59 : ¬ v 59 := u7x0 (d14861 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b153 : ¬ v 153 := u9x0 (d17785 v h) (neg2 b8) (neg2 b41) b75 b25 (neg2 b6) b76 b17 (neg2 b3)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b61 : v 61 := u5x1 h.g20.c2794 b57 b66 (neg2 b95) b68
  have b9 : ¬ v 9 := u4x0 h.g2.c191 (neg2 b11) (neg2 b61) (neg2 b62)
  have b37 : ¬ v 37 := u4x0 h.g8.c695 (neg2 b38) (neg2 b61) (neg2 b62)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d17804 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 68 ∨ ¬ v 115 ∨ v 5 ∨ v 41 ∨ v 75 ∨ ¬ v 106 ∨ v 76 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b163 : ¬ v 163 := u5x1 (d17168 v h) b5 b161 b162 b160
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b358 : ¬ v 358 := u2x0 h.g53.c7233 b184
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b171 : ¬ v 171 := u3x0 h.g27.c3574 (neg2 b68) b9
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  exact u5x5 (d17059 v h) (neg2 b244) b9 (neg2 b68) b359 b358

theorem d17807 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 35 ∨ ¬ v 115 ∨ v 66 ∨ v 41 ∨ ¬ v 27 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b40 : v 40 := u5x4 h.g15.c1821 b33 b37 b66 (neg2 b83)
  have b48 : v 48 := u5x4 h.g17.c2143 b41 b45 b66 b67
  exact u4x4 h.g7.c634 (neg2 b35) (neg2 b40) (neg2 b43) (neg2 b48)

theorem d17808 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 115 ∨ v 5 ∨ v 41 ∨ v 75 ∨ ¬ v 78 ∨ ¬ v 27 ∨ ¬ v 106 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b68 : v 68 := u7x1 (d17793 v h) b67 (neg2 b35) b66 (neg2 b27) (neg2 b6) (neg2 b3)
  have b43 : v 43 := u9x0 (d17804 v h) (neg2 b68) (neg2 b115) b5 b41 b75 (neg2 b106) b76 b17
  have b29 : ¬ v 29 := u8x0 (d17807 v h) (neg2 b43) (neg2 b35) (neg2 b115) b66 b41 (neg2 b27) b33
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b40 : ¬ v 40 := u4x3 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35)
  have b48 : ¬ v 48 := u4x3 h.g6.c550 (neg2 b27) (neg2 b32) (neg2 b43)
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b45 : v 45 := u5x1 h.g17.c2143 b41 b66 b67 b48
  exact u4x4 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43) (neg2 b45)

theorem d17809 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 5 ∨ v 41 ∨ v 75 ∨ ¬ v 78 ∨ ¬ v 27 ∨ ¬ v 106 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b35 : ¬ v 35 := u13x0 (d17808 v h) (neg2 b115) b5 b41 b75 (neg2 b78) (neg2 b27) (neg2 b106) (neg2 b6) b76 b33 b17 (neg2 b3)
  have b153 : v 153 := u5x2 h.g36.c4664 b5 b35 b189 b225
  have b43 : v 43 := u5x2 h.g36.c4682 b5 b35 b189 b225
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b68 : ¬ v 68 := u2x0 (d16341 v h) (neg2 b152)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  exact u4x4 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d17810 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 67 ∨ ¬ v 116 ∨ v 5 ∨ v 41 ∨ v 75 ∨ ¬ v 106 ∨ v 76 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b87 : v 87 := u4x1 (d11926 v h) b41 b86 (neg2 b116)
  have b163 : ¬ v 163 := u5x1 (d17168 v h) b5 b161 b162 b160
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b330 : ¬ v 330 := u2x0 h.g50.c7001 b180
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  exact u5x5 (d17010 v h) (neg2 b244) b9 (neg2 b67) b330 b331

theorem d17811 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 43 ∨ ¬ v 35 ∨ v 80 ∨ v 77 ∨ ¬ v 69 ∨ ¬ v 6 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x1 h.g7.c632 (neg2 b35) (neg2 b43) (neg2 b46)
  have b12 : ¬ v 12 := u4x1 h.g3.c296 (neg2 b6) (neg2 b43) (neg2 b46)
  have b36 : v 36 := u5x0 h.g17.c2023 b77 b38 b79 b80
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d17812 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 35 ∨ v 79 ∨ v 80 ∨ v 77 ∨ ¬ v 69 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : ¬ v 46 := u8x0 (d17811 v h) (neg2 b43) (neg2 b35) b80 b77 (neg2 b69) (neg2 b6) b79
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b8 : ¬ v 8 := u4x1 h.g3.c294 (neg2 b6) (neg2 b43) (neg2 b44)
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b12 : v 12 := u5x2 h.g11.c1237 b8 (neg2 b69) b79 b80
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  exact u4x4 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d17813 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 116 ∨ v 5 ∨ v 41 ∨ v 75 ∨ ¬ v 27 ∨ ¬ v 106 ∨ ¬ v 69 ∨ ¬ v 6 ∨ v 76 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b67 : v 67 := u7x0 (d17793 v h) b68 (neg2 b35) b66 (neg2 b27) (neg2 b6) (neg2 b3)
  have b43 : v 43 := u9x0 (d17810 v h) (neg2 b67) (neg2 b116) b5 b41 b75 (neg2 b106) b76 b17
  exact u7x7 (d17812 v h) (neg2 b43) (neg2 b35) b79 b80 b77 (neg2 b69) (neg2 b6)

theorem d17814 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 41 ∨ v 75 ∨ ¬ v 78 ∨ ¬ v 27 ∨ ¬ v 106 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b115 : ¬ v 115 := u14x0 (d17809 v h) b5 b41 b75 (neg2 b78) (neg2 b27) (neg2 b106) (neg2 b74) (neg2 b6) b76 b33 b189 b17 (neg2 b3)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b35 : ¬ v 35 := u13x0 (d17813 v h) (neg2 b116) b5 b41 b75 (neg2 b27) (neg2 b106) (neg2 b69) (neg2 b6) b76 b79 b17 (neg2 b3)
  have b153 : v 153 := u5x2 h.g36.c4664 b5 b35 b189 b225
  have b43 : v 43 := u5x2 h.g36.c4682 b5 b35 b189 b225
  have b151 : v 151 := u6x1 (d17569 v h) (neg2 b74) b115 b33 (neg2 b153) b17
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b67 : ¬ v 67 := u2x1 (d16340 v h) (neg2 b151)
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  exact u4x4 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d17815 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 151 ∨ v 67 ∨ ¬ v 5 ∨ ¬ v 110 ∨ ¬ v 27 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 189 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b153 : v 153 := u8x0 (d17795 v h) b67 (neg2 b35) (neg2 b5) (neg2 b78) b25 (neg2 b27) b189
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b68 : ¬ v 68 := u2x0 (d16341 v h) (neg2 b152)
  have b80 : ¬ v 80 := u3x1 h.g25.c3453 (neg2 b152) b25
  have b66 : v 66 := u7x3 (d17793 v h) b67 b68 (neg2 b35) (neg2 b27) (neg2 b6) (neg2 b3)
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b7 : v 7 := u3x2 h.g22.c3169 (neg2 b110) (neg2 b66)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b38 : v 38 := u5x2 h.g17.c2077 b36 b37 b79 b80
  have b12 : v 12 := u5x2 h.g11.c1237 b8 (neg2 b69) b79 b80
  exact u4x4 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d17816 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 12 ∨ v 75 ∨ ¬ v 6 ∨ v 76 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  exact u5x5 h.g21.c2917 b59 b73 b62 b75 b76

theorem d17817 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 196 ∨ v 198 ∨ v 197 ∨ v 41 ∨ v 75 ∨ v 25 ∨ ¬ v 6 ∨ v 76 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b57 : ¬ v 57 := u7x0 (d17816 v h) (neg2 b12) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b199 : v 199 := u4x3 (d8013 v h) b41 b57 b17
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  exact u5x5 h.g19.c2619 b51 (neg2 b89) b54 b75 b76

theorem d17818 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 43 ∨ v 153 ∨ v 197 ∨ ¬ v 38 ∨ ¬ v 115 ∨ ¬ v 5 ∨ v 41 ∨ v 75 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b7 : v 7 := u7x6 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b12 : ¬ v 12 := u11x0 (d17817 v h) b196 b198 b197 b41 b75 b25 (neg2 b6) b76 b17 (neg2 b3)
  have b80 : v 80 := u5x4 h.g11.c1237 b8 (neg2 b69) b12 b79
  have b57 : v 57 := u18x7 (d17801 v h) b153 (neg2 b115) (neg2 b38) (neg2 b5) b12 b165 (neg2 b46) b75 b25 (neg2 b27) (neg2 b74) (neg2 b6) b76 b189 b79 b17 b18
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b49 : ¬ v 49 := u7x0 (d16681 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b240 : ¬ v 240 := u6x2 (d17286 v h) b8 (neg2 b69) b239 b238 b237
  exact u4x4 (d8044 v h) b240 b25 b49 b41

theorem d17819 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 68 ∨ v 198 ∨ v 197 ∨ ¬ v 5 ∨ v 41 ∨ v 75 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b196 : v 196 := u11x1 (d17817 v h) (neg2 b12) b198 b197 b41 b75 b25 (neg2 b6) b76 b17 (neg2 b3)
  have b7 : v 7 := u4x1 (d7917 v h) b79 (neg2 b68) b11
  have b19 : v 19 := u3x2 h.g28.c3734 (neg2 b196) (neg2 b74)
  exact u4x4 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19) (neg2 b20)

theorem d17820 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 153 ∨ v 233 ∨ v 197 ∨ ¬ v 38 ∨ ¬ v 115 ∨ ¬ v 5 ∨ v 41 ∨ v 75 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b68 : v 68 := u17x0 (d17818 v h) b43 b153 b197 (neg2 b38) (neg2 b115) (neg2 b5) b41 b75 (neg2 b27) (neg2 b74) (neg2 b6) b76 b189 b17 (neg2 b3) b18
  have b12 : ¬ v 12 := u15x0 (d17819 v h) (neg2 b68) b198 b197 (neg2 b5) b41 b75 (neg2 b20) b25 (neg2 b74) (neg2 b6) b76 b79 b17 (neg2 b3)
  have b57 : v 57 := u18x7 (d17801 v h) b153 (neg2 b115) (neg2 b38) (neg2 b5) b12 b165 (neg2 b46) b75 b25 (neg2 b27) (neg2 b74) (neg2 b6) b76 b189 b79 b17 b18
  have b49 : ¬ v 49 := u7x0 (d16681 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b235 : v 235 := u4x1 (d8017 v h) b17 b41 b49
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b377 : v 377 := u5x4 (d17093 v h) b43 (neg2 b235) (neg2 b88) b376
  have b93 : v 93 := u4x0 (d17273 v h) (neg2 b235) b233 b234
  have b58 : v 58 := u3x2 h.g22.c3101 (neg2 b101) (neg2 b93)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b62 : v 62 := u5x2 h.g21.c2944 b59 (neg2 b93) b75 b76
  have b218 : v 218 := u4x2 (d17264 v h) b89 (neg2 b220) b219
  have b11 : ¬ v 11 := u4x1 h.g2.c179 (neg2 b2) (neg2 b58) (neg2 b62)
  have b90 : v 90 := u2x1 h.g30.c3872 (neg2 b218)
  have b7 : v 7 := u4x1 (d7917 v h) b79 (neg2 b68) b11
  have b52 : v 52 := u3x2 h.g22.c3174 (neg2 b110) (neg2 b90)
  have b51 : v 51 := u5x0 h.g19.c2583 b73 (neg2 b90) b75 b76
  exact u4x4 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51) (neg2 b52)

theorem d17822 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 8 ∨ ¬ v 43 ∨ v 156 ∨ v 67 ∨ v 4 ∨ ¬ v 5 ∨ v 25 ∨ ¬ v 27 ∨ v 154 ∨ ¬ v 74 ∨ v 118 ∨ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b70 : ¬ v 70 := u3x1 h.g22.c3170 (neg2 b110) b8
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b80 : v 80 := u5x4 h.g11.c1237 b8 (neg2 b69) b12 b79
  have b72 : ¬ v 72 := u5x4 h.g11.c1238 b8 (neg2 b69) b12 b79
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b71 : v 71 := u7x6 (d16599 v h) (neg2 b43) (neg2 b5) (neg2 b27) (neg2 b29) b72 b70
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d17823 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 41 ∨ v 75 ∨ v 25 ∨ ¬ v 6 ∨ v 76 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : ¬ v 57 := u7x0 (d17816 v h) (neg2 b12) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d17824 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 115 ∨ v 12 ∨ ¬ v 5 ∨ v 41 ∨ v 25 ∨ ¬ v 27 ∨ v 154 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 118 ∨ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b8 : v 8 := u14x1 (d17822 v h) b12 (neg2 b43) b156 b67 b4 (neg2 b5) b25 (neg2 b27) b154 (neg2 b74) b118 b79 b18
  have b80 : v 80 := u7x3 (d14860 v h) (neg2 b43) (neg2 b8) b79 b77 (neg2 b5) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b88 : ¬ v 88 := u5x4 h.g17.c2142 b41 b45 b66 b67
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d17825 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 75 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b41 : ¬ v 41 := u11x0 (d17803 v h) b75 (neg2 b27) (neg2 b74) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b12 : ¬ v 12 := u8x0 (d17823 v h) b41 b75 b25 (neg2 b6) b76 b73 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b5 : v 5 := u15x0 (d17814 v h) b41 b75 (neg2 b78) (neg2 b27) (neg2 b106) (neg2 b69) (neg2 b74) (neg2 b6) b76 b33 b189 b79 b17 (neg2 b3)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b35 : ¬ v 35 := u13x0 (d17815 v h) b151 b67 (neg2 b5) (neg2 b110) (neg2 b27) (neg2 b69) (neg2 b74) (neg2 b6) b189 b79 b17 (neg2 b3)
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b43 : ¬ v 43 := u13x0 (d17824 v h) (neg2 b115) b12 (neg2 b5) b41 b25 (neg2 b27) b154 (neg2 b74) (neg2 b6) b118 b79 b18
  have b153 : v 153 := u17x1 (d17820 v h) b43 b233 b197 (neg2 b38) (neg2 b115) (neg2 b5) b41 b75 (neg2 b27) (neg2 b74) (neg2 b6) b76 b189 b17 (neg2 b3) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b80 : ¬ v 80 := u3x1 h.g25.c3453 (neg2 b152) b25
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b235 : ¬ v 235 := u7x6 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199)
  have b59 : ¬ v 59 := u7x0 (d14861 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b57 : v 57 := u4x2 (d13273 v h) b59 (neg2 b153) (neg2 b199)
  exact u7x7 (d16681 v h) (neg2 b49) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)

theorem d17826 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b41 : ¬ v 41 := u11x0 (d17803 v h) b75 (neg2 b27) (neg2 b74) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b5 : v 5 := u15x0 (d17814 v h) b41 b75 (neg2 b78) (neg2 b27) (neg2 b106) (neg2 b69) (neg2 b74) (neg2 b6) b76 b33 b189 b79 b17 (neg2 b3)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b12 : ¬ v 12 := u8x0 (d17823 v h) b41 b75 b25 (neg2 b6) b76 b73 (neg2 b3)
  have b115 : ¬ v 115 := u11x0 (d17825 v h) b75 (neg2 b27) (neg2 b74) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b43 : ¬ v 43 := u7x0 (d14860 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b59 : ¬ v 59 := u7x0 (d14861 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b58 : ¬ v 58 := u4x2 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b62)
  have b50 : v 50 := u5x3 h.g36.c4554 b26 b132 b42 b58
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d17827 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 41 ∨ v 43 ∨ ¬ v 35 ∨ v 66 ∨ v 80 ∨ ¬ v 84 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b38 : ¬ v 38 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35)
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b36 : v 36 := u5x0 h.g17.c2023 b77 b38 b79 b80
  have b39 : ¬ v 39 := u4x1 h.g7.c637 (neg2 b36) (neg2 b44) (neg2 b47)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  exact u5x5 h.g15.c1823 b33 b37 b66 b39 (neg2 b84)

theorem d17828 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 11 ∨ ¬ v 35 ∨ v 66 ∨ v 80 ∨ v 68 ∨ ¬ v 84 ∨ v 153 ∨ ¬ v 21 ∨ v 156 ∨ v 228 ∨ v 192 ∨ v 25 ∨ ¬ v 27 ∨ v 154 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 189 ∨ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b31 : v 31 := u5x3 h.g13.c1578 b25 b29 b66 b68
  have b39 : ¬ v 39 := u4x3 h.g6.c521 (neg2 b27) (neg2 b31) (neg2 b35)
  have b14 : ¬ v 14 := u4x1 h.g2.c241 (neg2 b6) (neg2 b27) (neg2 b31)
  exact u5x5 h.g43.c5883 b14 b39 b158 b194 b230

theorem d17829 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b75 : v 75 := u10x0 (d17826 v h) (neg2 b27) (neg2 b74) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b67 : v 67 := u7x0 (d17793 v h) b68 (neg2 b35) b66 (neg2 b27) (neg2 b6) (neg2 b3)
  have b43 : ¬ v 43 := u7x0 (d17812 v h) (neg2 b35) b79 b80 b77 (neg2 b69) (neg2 b6)
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b8 : ¬ v 8 := u20x0 (d17828 v h) (neg2 b11) (neg2 b35) b66 b80 b68 (neg2 b84) b153 (neg2 b21) b156 b228 b192 b25 (neg2 b27) b154 (neg2 b74) (neg2 b6) b189 b79 b18
  have b12 : v 12 := u5x2 h.g11.c1237 b8 (neg2 b69) b79 b80
  have b38 : ¬ v 38 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35)
  have b41 : ¬ v 41 := u16x1 (d17827 v h) (neg2 b12) b43 (neg2 b35) b66 b80 (neg2 b84) (neg2 b21) (neg2 b20) b77 (neg2 b6) b76 b33 b79 b73 (neg2 b3)
  have b36 : v 36 := u5x0 h.g17.c2023 b77 b38 b79 b80
  have b87 : v 87 := u4x1 (d11926 v h) b41 b86 (neg2 b116)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b46 : v 46 := u5x2 h.g18.c2270 b43 b73 (neg2 b87) b76
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  exact u4x4 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45) (neg2 b46)

theorem d17830 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ v 68 ∨ ¬ v 84 ∨ v 153 ∨ v 156 ∨ v 228 ∨ v 192 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 27 ∨ v 154 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 189 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b29 : ¬ v 29 := u6x0 (d17710 v h) (neg2 b35) (neg2 b5) (neg2 b27) b153 b189
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b31 : v 31 := u5x3 h.g14.c1587 b25 b29 (neg2 b78) b68
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b39 : ¬ v 39 := u4x3 h.g6.c521 (neg2 b27) (neg2 b31) (neg2 b35)
  have b14 : ¬ v 14 := u4x1 h.g2.c241 (neg2 b6) (neg2 b27) (neg2 b31)
  exact u5x5 h.g43.c5883 b14 b39 b158 b194 b230

theorem d17831 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 41 ∨ ¬ v 5 ∨ v 80 ∨ v 153 ∨ ¬ v 21 ∨ v 228 ∨ v 192 ∨ v 120 ∨ v 77 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 118 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b87 : ¬ v 87 := u5x3 h.g18.c2270 b43 b73 b46 b76
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b44)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b10 : ¬ v 10 := u4x0 h.g3.c275 (neg2 b12) (neg2 b37) (neg2 b38)
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d17832 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 162 ∨ ¬ v 5 ∨ v 80 ∨ v 153 ∨ ¬ v 75 ∨ v 77 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 118 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b12 : ¬ v 12 := u18x0 (d17831 v h) (neg2 b41) (neg2 b5) b80 b153 (neg2 b21) b228 b192 b120 b77 (neg2 b74) (neg2 b6) b76 b118 b189 b17 (neg2 b3) b18
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b10 : ¬ v 10 := u4x1 h.g2.c215 (neg2 b8) (neg2 b20) (neg2 b21)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b9 : v 9 := u7x1 (d9533 v h) b225 (neg2 b21) b189 b153 (neg2 b20) b7
  have b46 : v 46 := u5x2 h.g18.c2348 b44 b77 b79 b80
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b230 : v 230 := u5x4 h.g40.c5251 b10 b37 b45 b194
  exact u6x6 (d16977 v h) (neg2 b230) b18 b310 (neg2 b74) b311 b309

theorem d17833 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 5 ∨ v 153 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  exact u7x7 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20) b7

theorem d17834 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b75 : v 75 := u10x0 (d17826 v h) (neg2 b27) (neg2 b74) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b5 : v 5 := u10x0 (d17829 v h) (neg2 b27) (neg2 b74) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u16x0 (d17830 v h) (neg2 b5) b68 (neg2 b84) b153 b156 b228 b192 (neg2 b78) b25 (neg2 b27) b154 (neg2 b74) (neg2 b6) b189 b18
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b41 : ¬ v 41 := u15x0 (d17832 v h) b162 (neg2 b5) b80 b153 (neg2 b75) b77 (neg2 b74) (neg2 b6) b76 b118 b189 b17 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b19 : ¬ v 19 := u6x0 (d17833 v h) (neg2 b5) b153 (neg2 b21) (neg2 b20) b189
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d17835 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 42 ∨ v 43 ∨ v 196 ∨ v 233 ∨ v 197 ∨ v 127 ∨ ¬ v 26 ∨ ¬ v 77 ∨ v 27 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b199 : v 199 := u8x2 (d15844 v h) b42 b234 (neg2 b26) b18 b127 b233 (neg2 b25)
  exact u6x6 (d17228 v h) (neg2 b77) b27 b196 (neg2 b199) b198 b197

theorem d17836 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 160 ∨ v 161 ∨ v 156 ∨ ¬ v 77 ∨ v 27 ∨ v 154 ∨ ¬ v 74 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b163 : ¬ v 163 := u6x2 (d17172 v h) (neg2 b77) b27 b161 b162 b160
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  exact u3x3 (d17360 v h) b17 b266 b267

theorem d17837 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b27 : ¬ v 27 := u9x0 (d17834 v h) (neg2 b74) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b75 : v 75 := u7x1 (d15558 v h) b76 (neg2 b26) (neg2 b77) (neg2 b2) b27 b5
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b37 : v 37 := u5x1 h.g17.c2060 b36 b78 b79 (neg2 b84)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b88 : v 88 := u10x0 (d17836 v h) b160 b161 b156 (neg2 b77) b27 b154 (neg2 b74) b17 b18
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  exact u11x11 (d17835 v h) (neg2 b88) b42 b43 b196 b233 b197 b127 (neg2 b26) (neg2 b77) b27 b18

theorem d17838 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 35 ∨ v 14 ∨ v 67 ∨ v 25 ∨ ¬ v 27 ∨ v 115 ∨ ¬ v 70 ∨ ¬ v 6 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b16 : v 16 := u5x4 h.g11.c1209 b8 b77 (neg2 b70) b14
  have b80 : v 80 := u5x4 h.g11.c1207 b8 b77 (neg2 b70) b14
  have b32 : ¬ v 32 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b27)
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b37 : v 37 := u5x1 h.g15.c1827 b33 (neg2 b82) b67 b40
  have b29 : v 29 := u5x1 h.g13.c1574 b25 b66 b67 b32
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d17839 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 153 ∨ v 44 ∨ ¬ v 8 ∨ ¬ v 35 ∨ ¬ v 47 ∨ v 67 ∨ v 25 ∨ ¬ v 27 ∨ v 101 ∨ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 189 ∨ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b46 : v 46 := u5x2 h.g18.c2348 b44 b77 b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b30 : ¬ v 30 := u4x1 h.g6.c520 (neg2 b27) (neg2 b35) (neg2 b38)
  have b39 : ¬ v 39 := u4x1 h.g7.c642 (neg2 b38) (neg2 b46) (neg2 b47)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b34 : ¬ v 34 := u11x1 (d16708 v h) b39 (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76 b77 b73
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  exact u9x9 (d17784 v h) b153 b30 (neg2 b26) b67 (neg2 b35) b25 (neg2 b27) (neg2 b2) b189

theorem d17840 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 41 ∨ v 5 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b74 : ¬ v 74 := u8x0 (d17837 v h) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b57 : ¬ v 57 := u7x4 (d16713 v h) (neg2 b41) b74 (neg2 b6) b76 b73 (neg2 b3)
  have b14 : ¬ v 14 := u7x1 (d16780 v h) b74 (neg2 b6) b76 b57 b17 (neg2 b3)
  have b8 : v 8 := u10x0 (d17838 v h) (neg2 b35) b14 b67 b25 (neg2 b27) b115 (neg2 b70) (neg2 b6) b33
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b80 : v 80 := u16x0 (d17839 v h) b153 b44 (neg2 b8) (neg2 b35) (neg2 b47) b67 b25 (neg2 b27) b101 b74 (neg2 b6) b76 b189 b79 b73
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b40 : v 40 := u5x4 h.g17.c2016 b36 b77 (neg2 b82) b79
  have b68 : v 68 := u7x1 (d17793 v h) b67 (neg2 b35) b66 (neg2 b27) (neg2 b6) (neg2 b3)
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b88 : ¬ v 88 := u5x4 h.g18.c2331 b44 b77 b78 b79
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b19 : ¬ v 19 := u8x2 (d12431 v h) (neg2 b35) (neg2 b40) b79 (neg2 b6) (neg2 b70) b78 b77
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b59 : ¬ v 59 := u11x1 (d17440 v h) b5 (neg2 b29) (neg2 b82) b66 b57 b33 (neg2 b27) b106 b153 b189
  have b39 : ¬ v 39 := u4x0 h.g7.c644 (neg2 b40) (neg2 b47) (neg2 b48)
  have b42 : ¬ v 42 := u4x2 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b48)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b230 : ¬ v 230 := u5x2 (d16901 v h) b94 b226 b228 b229
  have b158 : ¬ v 158 := u13x0 (d17528 v h) (neg2 b63) b57 b59 b4 (neg2 b34) b156 b157 b153 b189 (neg2 b70) b17 b18
  have b194 : ¬ v 194 := u5x3 h.g35.c4468 b18 b127 b42 b235
  exact u5x5 h.g43.c5883 b14 b39 b158 b194 b230

theorem d17841 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 5 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b74 : ¬ v 74 := u8x0 (d17837 v h) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b57 : ¬ v 57 := u7x4 (d16713 v h) (neg2 b41) b74 (neg2 b6) b76 b73 (neg2 b3)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b14 : ¬ v 14 := u7x1 (d16780 v h) b74 (neg2 b6) b76 b57 b17 (neg2 b3)
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b8 : v 8 := u10x0 (d17838 v h) (neg2 b35) b14 b67 b25 (neg2 b27) b115 (neg2 b70) (neg2 b6) b33
  have b153 : v 153 := u11x0 (d17840 v h) (neg2 b41) b5 (neg2 b27) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b51 : ¬ v 51 := u6x0 (d17570 v h) (neg2 b8) b25 (neg2 b6) (neg2 b153) (neg2 b3)
  have b49 : v 49 := u4x2 (d8010 v h) b57 (neg2 b153) b17
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  exact u4x4 h.g8.c706 (neg2 b41) (neg2 b47) (neg2 b49) (neg2 b55)

theorem d17842 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b57 : ¬ v 57 := u7x0 (d12478 v h) (neg2 b3) b73 (neg2 b14) b76 (neg2 b6) b74
  exact u7x7 (d16780 v h) b74 (neg2 b14) (neg2 b6) b76 b57 b17 (neg2 b3)

theorem d17843 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 153 ∨ ¬ v 8 ∨ ¬ v 35 ∨ v 41 ∨ v 67 ∨ ¬ v 13 ∨ v 25 ∨ ¬ v 27 ∨ v 115 ∨ v 101 ∨ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 189 ∨ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b44 : ¬ v 44 := u4x2 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b47)
  have b80 : v 80 := u16x0 (d17839 v h) b153 b44 (neg2 b8) (neg2 b35) (neg2 b47) b67 b25 (neg2 b27) b101 b74 (neg2 b6) b76 b189 b79 b73
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b88 : ¬ v 88 := u5x4 h.g18.c2331 b44 b77 b78 b79
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d17844 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 44 ∨ ¬ v 43 ∨ v 36 ∨ ¬ v 35 ∨ v 77 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b46 : v 46 := u5x2 h.g18.c2348 b44 b77 b79 b80
  exact u4x4 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b43) (neg2 b46)

theorem d17845 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 8 ∨ ¬ v 35 ∨ v 25 ∨ v 115 ∨ ¬ v 6 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b80 : v 80 := u7x0 (d17844 v h) b44 (neg2 b43) b36 (neg2 b35) b77 b79
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b40 : v 40 := u5x4 h.g17.c2016 b36 b77 (neg2 b82) b79
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  exact u4x4 h.g7.c634 (neg2 b35) (neg2 b40) (neg2 b43) (neg2 b48)

theorem d17846 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 41 ∨ v 67 ∨ ¬ v 13 ∨ v 25 ∨ ¬ v 27 ∨ v 14 ∨ v 115 ∨ v 151 ∨ v 101 ∨ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u10x0 (d17838 v h) (neg2 b35) b14 b67 b25 (neg2 b27) b115 (neg2 b70) (neg2 b6) b33
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b43 : ¬ v 43 := u7x0 (d17845 v h) (neg2 b8) (neg2 b35) b25 b115 (neg2 b6) b79
  have b153 : v 153 := u17x1 (d17843 v h) b43 (neg2 b8) (neg2 b35) b41 b67 (neg2 b13) b25 (neg2 b27) b115 b101 b74 (neg2 b6) b76 b189 b79 b73
  have b80 : ¬ v 80 := u6x0 (d17566 v h) b151 b115 b25 b33 (neg2 b153)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b82 : ¬ v 82 := u5x2 h.g16.c2014 b36 b77 b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b152 : v 152 := u5x3 (d17164 v h) b25 (neg2 b78) (neg2 b153) b151
  exact u3x3 h.g25.c3454 (neg2 b152) (neg2 b84) b33

theorem d17847 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : ¬ v 74 := u8x0 (d17837 v h) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b14 : ¬ v 14 := u6x0 (d17842 v h) b74 (neg2 b6) b76 b17 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b41 : ¬ v 41 := u10x0 (d17841 v h) b5 (neg2 b27) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b35 : ¬ v 35 := u17x0 (d17846 v h) b41 b67 (neg2 b13) b25 (neg2 b27) b14 b115 b151 b101 b74 (neg2 b6) b76 b33 b189 b79 b73
  have b163 : ¬ v 163 := u5x2 h.g36.c4673 b5 b35 b189 b225
  have b153 : v 153 := u5x2 h.g36.c4664 b5 b35 b189 b225
  have b43 : v 43 := u5x2 h.g36.c4682 b5 b35 b189 b225
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b80 : ¬ v 80 := u6x0 (d17566 v h) b151 b115 b25 b33 (neg2 b153)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b86 : ¬ v 86 := u5x2 h.g18.c2339 b44 b77 b79 b80
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  exact u3x3 h.g23.c3222 (neg2 b116) (neg2 b88) b41

theorem d17848 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ v 25 ∨ ¬ v 27 ∨ v 115 ∨ v 151 ∨ v 101 ∨ ¬ v 6 ∨ v 33 ∨ v 189 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : v 78 := u7x6 (d12455 v h) (neg2 b35) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b153 : v 153 := u5x2 h.g34.c4420 b2 b34 b189 b225
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  exact u5x5 (d17164 v h) b25 (neg2 b78) (neg2 b153) b152 b151

theorem d17849 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 41 ∨ ¬ v 5 ∨ v 25 ∨ v 115 ∨ ¬ v 70 ∨ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b57 : ¬ v 57 := u7x4 (d16713 v h) (neg2 b41) b74 (neg2 b6) b76 b73 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : v 80 := u5x4 h.g11.c1201 b8 b77 (neg2 b70) b79
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b44 : v 44 := u5x0 h.g18.c2332 b77 b78 b79 b48
  have b95 : ¬ v 95 := u6x0 (d16830 v h) (neg2 b6) b79 b77 (neg2 b5) b78
  have b59 : ¬ v 59 := u6x3 (d14898 v h) b79 b78 (neg2 b6) b77 (neg2 b5)
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b60 : v 60 := u5x0 h.g21.c2981 b77 b78 b79 (neg2 b96)
  exact u4x4 h.g8.c749 (neg2 b44) (neg2 b47) (neg2 b60) (neg2 b63)

theorem d17850 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 36 ∨ v 44 ∨ ¬ v 8 ∨ ¬ v 47 ∨ ¬ v 39 ∨ ¬ v 5 ∨ v 77 ∨ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b59 : ¬ v 59 := u7x0 (d14861 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b46 : v 46 := u5x2 h.g18.c2348 b44 b77 b79 b80
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b60 : ¬ v 60 := u4x2 h.g8.c693 (neg2 b36) (neg2 b39) (neg2 b63)
  have b62 : ¬ v 62 := u4x2 h.g8.c754 (neg2 b46) (neg2 b47) (neg2 b63)
  exact u5x5 h.g21.c2998 b60 b77 b62 b79 b80

theorem d17851 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 44 ∨ ¬ v 8 ∨ ¬ v 47 ∨ v 57 ∨ ¬ v 39 ∨ ¬ v 5 ∨ v 25 ∨ v 115 ∨ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : v 80 := u13x0 (d17850 v h) (neg2 b36) b44 (neg2 b8) (neg2 b47) (neg2 b39) (neg2 b5) b77 b74 (neg2 b6) b76 b79 b73
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b95 : ¬ v 95 := u6x0 (d16830 v h) (neg2 b6) b79 b77 (neg2 b5) b78
  have b59 : ¬ v 59 := u6x3 (d14898 v h) b79 b78 (neg2 b6) b77 (neg2 b5)
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b60 : v 60 := u5x0 h.g21.c2981 b77 b78 b79 (neg2 b96)
  exact u4x4 h.g8.c693 (neg2 b36) (neg2 b39) (neg2 b60) (neg2 b63)

theorem d17852 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 39 ∨ ¬ v 5 ∨ v 25 ∨ v 115 ∨ ¬ v 70 ∨ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 189 ∨ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b57 : ¬ v 57 := u7x4 (d16713 v h) (neg2 b41) b74 (neg2 b6) b76 b73 (neg2 b3)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b8 : v 8 := u12x0 (d17849 v h) (neg2 b41) (neg2 b5) b25 b115 (neg2 b70) b74 (neg2 b6) b76 b79 b73 (neg2 b3)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u14x0 (d17851 v h) b44 (neg2 b8) (neg2 b47) b57 (neg2 b39) (neg2 b5) b25 b115 b74 (neg2 b6) b76 b79 b73
  exact u5x5 h.g38.c4926 b7 b36 b44 b189 b225

theorem d17853 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 154 ∨ ¬ v 39 ∨ ¬ v 5 ∨ v 25 ∨ v 250 ∨ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b80 : v 80 := u5x4 h.g11.c1201 b8 b77 (neg2 b70) b79
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b19 : ¬ v 19 := u7x3 (d12463 v h) b79 (neg2 b6) (neg2 b70) (neg2 b5) b78 b77
  have b59 : ¬ v 59 := u6x3 (d14898 v h) b79 b78 (neg2 b6) b77 (neg2 b5)
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b4 : ¬ v 4 := u4x0 h.g3.c265 (neg2 b16) (neg2 b34) (neg2 b40)
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b58 : ¬ v 58 := u4x2 h.g8.c684 (neg2 b34) (neg2 b39) (neg2 b63)
  have b64 : ¬ v 64 := u4x3 h.g8.c700 (neg2 b39) (neg2 b40) (neg2 b63)
  have b96 : ¬ v 96 := u8x0 (d17414 v h) b154 b58 b4 b118 b156 b120 (neg2 b70)
  have b60 : v 60 := u5x0 h.g21.c2982 b77 b78 b79 b64
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b13 : ¬ v 13 := u4x1 h.g2.c189 (neg2 b7) (neg2 b60) (neg2 b63)
  have b36 : ¬ v 36 := u4x0 h.g8.c693 (neg2 b39) (neg2 b60) (neg2 b63)
  have b252 : ¬ v 252 := u4x1 (d17305 v h) b13 b251 b250
  have b84 : ¬ v 84 := u3x1 h.g22.c3188 (neg2 b112) b36
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b339 : v 339 := u5x3 (d17020 v h) b252 b337 b338 (neg2 b75)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : ¬ v 199 := u3x1 h.g51.c7078 (neg2 b339) b19
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d17854 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 36 ∨ ¬ v 8 ∨ v 41 ∨ ¬ v 39 ∨ ¬ v 5 ∨ v 25 ∨ v 115 ∨ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b44 : ¬ v 44 := u4x2 h.g7.c637 (neg2 b36) (neg2 b39) (neg2 b47)
  have b80 : v 80 := u13x0 (d17850 v h) (neg2 b36) b44 (neg2 b8) (neg2 b47) (neg2 b39) (neg2 b5) b77 b74 (neg2 b6) b76 b79 b73
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b88 : ¬ v 88 := u5x4 h.g18.c2331 b44 b77 b78 b79
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d17855 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 8 ∨ ¬ v 5 ∨ v 25 ∨ v 115 ∨ ¬ v 6 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : v 80 := u7x3 (d14860 v h) (neg2 b43) (neg2 b8) b79 b77 (neg2 b5) (neg2 b6)
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  exact u4x4 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43) (neg2 b48)

theorem d17856 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b74 : ¬ v 74 := u8x0 (d17837 v h) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b14 : ¬ v 14 := u6x0 (d17842 v h) b74 (neg2 b6) b76 b17 (neg2 b3)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b5 : v 5 := u9x0 (d17847 v h) (neg2 b27) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u11x0 (d17848 v h) (neg2 b5) b25 (neg2 b27) b115 b151 b101 (neg2 b6) b33 b189 b79
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b41 : ¬ v 41 := u13x0 (d17852 v h) (neg2 b39) (neg2 b5) b25 b115 (neg2 b70) b74 (neg2 b6) b76 b189 b79 b73 (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b8 : v 8 := u14x0 (d17853 v h) b154 (neg2 b39) (neg2 b5) b25 b250 b74 (neg2 b6) b76 b33 b189 b79 b17 b18
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b43 : ¬ v 43 := u7x0 (d17855 v h) (neg2 b8) (neg2 b5) b25 b115 (neg2 b6) b79
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b36 : ¬ v 36 := u13x1 (d17854 v h) b43 (neg2 b8) b41 (neg2 b39) (neg2 b5) b25 b115 b74 (neg2 b6) b76 b79 b73
  have b44 : v 44 := u5x2 h.g38.c4926 b7 b36 b189 b225
  have b153 : v 153 := u5x2 h.g38.c4908 b7 b36 b189 b225
  have b80 : ¬ v 80 := u6x0 (d17566 v h) b151 b115 b25 b33 (neg2 b153)
  have b51 : ¬ v 51 := u6x0 (d17570 v h) (neg2 b8) b25 (neg2 b6) (neg2 b153) (neg2 b3)
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  have b54 : ¬ v 54 := u4x2 h.g8.c670 (neg2 b38) (neg2 b39) (neg2 b55)
  have b52 : ¬ v 52 := u4x2 h.g8.c721 (neg2 b44) (neg2 b47) (neg2 b55)
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d17857 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b41 : ¬ v 41 := u7x0 (d12203 v h) (neg2 b3) b76 b74 (neg2 b6) b73 (neg2 b25)
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  exact u4x4 (d8019 v h) b41 b57 b49 b17

theorem d17858 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 41 ∨ v 5 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b74 : ¬ v 74 := u8x0 (d17837 v h) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b25 : ¬ v 25 := u6x0 (d17857 v h) b74 (neg2 b6) b76 b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : ¬ v 27 := u8x0 (d17856 v h) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b80 : v 80 := u5x4 h.g11.c1201 b8 b77 (neg2 b70) b79
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b37 : v 37 := u5x1 h.g15.c1827 b33 (neg2 b82) b67 b40
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b44 : v 44 := u5x0 h.g18.c2332 b77 b78 b79 b48
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b26 : ¬ v 26 := u4x0 h.g6.c514 (neg2 b29) (neg2 b34) (neg2 b37)
  have b7 : ¬ v 7 := u4x0 h.g1.c133 (neg2 b13) (neg2 b44) (neg2 b47)
  have b154 : v 154 := u9x8 (d15426 v h) b18 b4 (neg2 b80) b101 b118 b111 b26 b27
  have b68 : ¬ v 68 := u3x1 h.g22.c3185 (neg2 b112) b7
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b63 : v 63 := u10x0 (d14652 v h) (neg2 b35) (neg2 b41) b66 (neg2 b3) b68 (neg2 b37) b76 b74 b73
  exact u10x10 (d17436 v h) (neg2 b2) b5 (neg2 b63) (neg2 b34) b74 b76 b153 b189 b73 b18

theorem d17859 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 36 ∨ ¬ v 47 ∨ v 67 ∨ ¬ v 13 ∨ v 25 ∨ ¬ v 31 ∨ v 115 ∨ v 101 ∨ v 33 ∨ v 189 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b82 : ¬ v 82 := u5x2 h.g16.c2014 b36 b77 b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b42 : ¬ v 42 := u4x2 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b47)
  have b2 : ¬ v 2 := u4x0 h.g0.c68 (neg2 b13) (neg2 b26) (neg2 b31)
  have b34 : v 34 := u5x1 h.g35.c4438 b2 b42 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  exact u8x8 (d12581 v h) b68 (neg2 b34) (neg2 b26) (neg2 b78) b33 b67 b66 b25

theorem d17860 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 5 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b74 : ¬ v 74 := u8x0 (d17837 v h) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b25 : ¬ v 25 := u6x0 (d17857 v h) b74 (neg2 b6) b76 b17 (neg2 b3)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u8x0 (d17856 v h) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b8 : v 8 := u10x0 (d17858 v h) (neg2 b41) b5 (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b80 : v 80 := u12x0 (d17859 v h) b36 (neg2 b47) b67 (neg2 b13) b25 (neg2 b31) b115 b101 b33 b189 b79
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b40 : v 40 := u5x4 h.g17.c2016 b36 b77 (neg2 b82) b79
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b88 : ¬ v 88 := u5x4 h.g18.c2331 b44 b77 b78 b79
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b19 : ¬ v 19 := u8x2 (d12431 v h) (neg2 b35) (neg2 b40) b79 (neg2 b6) (neg2 b70) b78 b77
  have b42 : ¬ v 42 := u4x2 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b48)
  have b15 : ¬ v 15 := u4x1 h.g1.c140 (neg2 b13) (neg2 b47) (neg2 b48)
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b184 : ¬ v 184 := u4x1 (d17209 v h) b15 b182 b183
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b370 : ¬ v 370 := u2x0 h.g54.c7332 b184
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b199 : v 199 := u5x3 h.g35.c4465 b18 b127 b42 b235
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b256 : v 256 := u5x0 (d17076 v h) b371 b369 (neg2 b80) b370
  exact u4x4 (d16909 v h) b274 b275 (neg2 b256) b15

theorem d17861 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 35 ∨ v 154 ∨ v 67 ∨ v 25 ∨ v 27 ∨ v 115 ∨ v 101 ∨ ¬ v 6 ∨ v 33 ∨ v 79 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u5x4 h.g11.c1201 b8 b77 (neg2 b70) b79
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b37 : v 37 := u5x1 h.g15.c1827 b33 (neg2 b82) b67 b40
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b26 : ¬ v 26 := u4x0 h.g6.c514 (neg2 b29) (neg2 b34) (neg2 b37)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  exact u9x9 (d15426 v h) b18 b4 (neg2 b80) b101 b118 b111 b26 b27 b154

theorem d17862 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 41 ∨ v 67 ∨ ¬ v 13 ∨ v 25 ∨ v 27 ∨ v 115 ∨ v 151 ∨ v 74 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 79 ∨ v 73 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b8 : v 8 := u12x0 (d17861 v h) (neg2 b35) b154 b67 b25 b27 b115 b101 (neg2 b6) b33 b79 b18
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b43 : ¬ v 43 := u7x0 (d17845 v h) (neg2 b8) (neg2 b35) b25 b115 (neg2 b6) b79
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b80 : v 80 := u12x0 (d17859 v h) b36 (neg2 b47) b67 (neg2 b13) b25 (neg2 b31) b115 b101 b33 b189 b79
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b44 : ¬ v 44 := u4x2 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b47)
  exact u5x5 h.g18.c2331 b44 b77 b78 b79 (neg2 b88)

theorem d17863 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b74 : ¬ v 74 := u8x0 (d17837 v h) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b25 : ¬ v 25 := u6x0 (d17857 v h) b74 (neg2 b6) b76 b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u8x0 (d17856 v h) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b41 : ¬ v 41 := u9x0 (d17860 v h) b5 (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u16x0 (d17862 v h) b41 b67 (neg2 b13) b25 b27 b115 b151 b74 (neg2 b6) b76 b33 b189 b79 b73 b18
  have b163 : ¬ v 163 := u5x2 h.g36.c4673 b5 b35 b189 b225
  have b153 : v 153 := u5x2 h.g36.c4664 b5 b35 b189 b225
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b80 : ¬ v 80 := u6x0 (d17566 v h) b151 b115 b25 b33 (neg2 b153)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b51 : ¬ v 51 := u6x0 (d17570 v h) (neg2 b8) b25 (neg2 b6) (neg2 b153) (neg2 b3)
  have b235 : ¬ v 235 := u10x0 (d9309 v h) (neg2 b199) b310 b366 b338 b19 b365 b337 b309 b5
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  exact u4x4 h.g6.c572 (neg2 b26) (neg2 b31) (neg2 b50) (neg2 b55)

theorem d17864 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u8x0 (d17837 v h) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b27 : ¬ v 27 := u8x0 (d17856 v h) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b25 : ¬ v 25 := u6x0 (d17857 v h) b74 (neg2 b6) b76 b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b5 : v 5 := u8x0 (d17863 v h) (neg2 b6) b76 b33 b189 b17 (neg2 b3) b18
  have b80 : v 80 := u6x0 (d15295 v h) (neg2 b107) b77 b27 (neg2 b5) (neg2 b6)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b19 : ¬ v 19 := u7x3 (d12463 v h) b79 (neg2 b6) (neg2 b70) (neg2 b5) b78 b77
  have b35 : ¬ v 35 := u7x0 (d12455 v h) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5) b78
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b160 : ¬ v 160 := u3x0 h.g26.c3504 (neg2 b82) b35
  have b41 : ¬ v 41 := u13x0 (d17852 v h) (neg2 b39) (neg2 b5) b25 b115 (neg2 b70) b74 (neg2 b6) b76 b189 b79 b73 (neg2 b3)
  have b26 : ¬ v 26 := u4x0 h.g6.c516 (neg2 b31) (neg2 b34) (neg2 b39)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  exact u2x2 (d12724 v h) (neg2 b267) (neg2 b261)

theorem d17865 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 189 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b33 : v 33 := u7x2 (d17864 v h) (neg2 b6) b76 b189 b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u5x2 h.g36.c4673 b5 b35 b189 b225
  have b153 : v 153 := u5x2 h.g36.c4664 b5 b35 b189 b225
  have b43 : v 43 := u5x2 h.g36.c4682 b5 b35 b189 b225
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b235 : ¬ v 235 := u10x0 (d9309 v h) (neg2 b199) b310 b366 b338 b19 b365 b337 b309 b5
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b248 : v 248 := u5x0 (d16971 v h) b310 (neg2 b74) b311 b309
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  have b75 : v 75 := u5x3 h.g19.c2592 b51 b73 b54 b76
  have b55 : v 55 := u5x3 h.g19.c2598 b51 b73 b54 b76
  have b252 : v 252 := u5x0 (d17020 v h) b337 b338 b339 (neg2 b75)
  have b13 : ¬ v 13 := u4x1 h.g1.c152 (neg2 b2) (neg2 b50) (neg2 b55)
  exact u4x4 (d16912 v h) b274 b275 (neg2 b252) b13

theorem d17866 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 43 ∨ ¬ v 41 ∨ v 35 ∨ ¬ v 33 ∨ v 76 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b38 : v 38 := u5x2 h.g16.c1945 b35 b73 (neg2 b83) b76
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  exact u4x4 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41) (neg2 b46)

theorem d17867 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 153 ∨ ¬ v 41 ∨ ¬ v 33 ∨ v 76 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b57 : ¬ v 57 := u6x1 (d14789 v h) (neg2 b41) b73 b76 b75 (neg2 b33)
  have b49 : ¬ v 49 := u6x0 (d14793 v h) (neg2 b41) b73 b76 b75 (neg2 b33)
  exact u4x4 (d8010 v h) b57 (neg2 b153) b49 b17

theorem d17868 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 189 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  exact u5x5 h.g41.c5495 b11 b38 b46 b189 b225

theorem d17869 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 189 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : v 5 := u8x0 (d17865 v h) b189 (neg2 b74) b76 (neg2 b6) b17 (neg2 b3) b18
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u7x2 (d17864 v h) (neg2 b6) b76 b189 b17 (neg2 b3) b18
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b115 : ¬ v 115 := u7x0 (d17866 v h) b43 (neg2 b41) b35 (neg2 b33) b76 b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b153 : v 153 := u7x0 (d17672 v h) b80 b77 (neg2 b33) (neg2 b6) b189 (neg2 b3)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b75 : v 75 := u6x0 (d17867 v h) (neg2 b153) (neg2 b41) (neg2 b33) b76 b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b157 : v 157 := u6x2 (d16890 v h) (neg2 b74) b18 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b12 : ¬ v 12 := u7x0 (d17868 v h) (neg2 b41) (neg2 b5) (neg2 b33) b189 (neg2 b6) (neg2 b3)
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b38 : ¬ v 38 := u4x1 h.g7.c621 (neg2 b33) (neg2 b41) (neg2 b46)
  exact u5x5 h.g17.c2023 b36 b77 b38 b79 b80

theorem d17870 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 189 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u8x0 (d17869 v h) b189 (neg2 b74) b76 (neg2 b6) b17 (neg2 b3) b18
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b5 : v 5 := u8x0 (d17865 v h) b189 (neg2 b74) b76 (neg2 b6) b17 (neg2 b3) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u7x2 (d17864 v h) (neg2 b6) b76 b189 b17 (neg2 b3) b18
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b38 : v 38 := u5x2 h.g16.c1945 b35 b73 (neg2 b83) b76
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b12 : ¬ v 12 := u8x0 (d17823 v h) b41 b75 b25 (neg2 b6) b76 b73 (neg2 b3)
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b43 : ¬ v 43 := u13x0 (d17824 v h) (neg2 b115) b12 (neg2 b5) b41 b25 (neg2 b27) b154 (neg2 b74) (neg2 b6) b118 b79 b18
  have b153 : v 153 := u17x1 (d17820 v h) b43 b233 b197 (neg2 b38) (neg2 b115) (neg2 b5) b41 b75 (neg2 b27) (neg2 b74) (neg2 b6) b76 b189 b17 (neg2 b3) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b80 : ¬ v 80 := u3x1 h.g25.c3453 (neg2 b152) b25
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b235 : ¬ v 235 := u7x6 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199)
  have b59 : ¬ v 59 := u7x0 (d14861 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b57 : v 57 := u4x2 (d13273 v h) b59 (neg2 b153) (neg2 b199)
  exact u7x7 (d16681 v h) (neg2 b49) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)

theorem d17871 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u7x2 (d17864 v h) (neg2 b6) b76 b189 b17 (neg2 b3) b18
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b5 : v 5 := u8x0 (d17865 v h) b189 (neg2 b74) b76 (neg2 b6) b17 (neg2 b3) b18
  have b41 : ¬ v 41 := u8x0 (d17869 v h) b189 (neg2 b74) b76 (neg2 b6) b17 (neg2 b3) b18
  have b115 : ¬ v 115 := u8x0 (d17870 v h) b189 (neg2 b74) b76 (neg2 b6) b17 (neg2 b3) b18
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b153 : v 153 := u7x0 (d17672 v h) b80 b77 (neg2 b33) (neg2 b6) b189 (neg2 b3)
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b151 : v 151 := u5x4 (d17164 v h) b25 (neg2 b78) (neg2 b153) b152
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b75 : ¬ v 75 := u3x1 h.g25.c3444 (neg2 b151) b17
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b12 : ¬ v 12 := u8x0 (d17823 v h) b41 b75 b25 (neg2 b6) b76 b73 (neg2 b3)
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b59 : ¬ v 59 := u7x0 (d14861 v h) (neg2 b8) b79 b80 b77 (neg2 b5) (neg2 b6)
  have b57 : v 57 := u4x2 (d13273 v h) b59 (neg2 b153) (neg2 b199)
  exact u8x8 (d17398 v h) b75 (neg2 b84) b59 (neg2 b57) b35 (neg2 b33) b76 b73

theorem d17872 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 189 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b75 : ¬ v 75 := u5x0 (d17777 v h) b33 (neg2 b189) (neg2 b74) b17
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  exact u8x8 (d16757 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b57 b17 (neg2 b3)

theorem d17873 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 41 ∨ ¬ v 189 ∨ ¬ v 69 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 6 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b25 : ¬ v 25 := u8x0 (d17872 v h) (neg2 b41) (neg2 b189) (neg2 b74) b76 (neg2 b6) b17 (neg2 b3)
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : ¬ v 75 := u5x0 (d17777 v h) b33 (neg2 b189) (neg2 b74) b17
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b8 : ¬ v 8 := u6x2 (d9847 v h) b57 (neg2 b189) (neg2 b168) (neg2 b6) (neg2 b163)
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b80 : v 80 := u5x4 h.g11.c1237 b8 (neg2 b69) b12 b79
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b187 : v 187 := u5x3 (d17219 v h) (neg2 b74) b17 b188 (neg2 b189)
  have b115 : v 115 := u4x1 (d17107 v h) b116 (neg2 b74) b17
  have b83 : ¬ v 83 := u3x1 h.g28.c3678 (neg2 b187) b33
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d17874 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 35 ∨ ¬ v 33 ∨ v 43 ∨ ¬ v 41 ∨ v 76 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  exact u4x4 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41) (neg2 b46)

theorem d17875 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b189 : v 189 := u7x0 (d17871 v h) (neg2 b74) b76 (neg2 b6) b17 (neg2 b3) b18
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b25 : ¬ v 25 := u8x0 (d17872 v h) (neg2 b41) (neg2 b189) (neg2 b74) b76 (neg2 b6) b17 (neg2 b3)
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b33 : v 33 := u10x0 (d17873 v h) (neg2 b41) (neg2 b189) (neg2 b69) (neg2 b74) b76 (neg2 b6) b79 b17 (neg2 b3)
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b115 : ¬ v 115 := u7x0 (d17866 v h) b43 (neg2 b41) b35 (neg2 b33) b76 b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b75 : v 75 := u7x0 (d17874 v h) b35 (neg2 b33) b43 (neg2 b41) b76 b73
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b188 : v 188 := u5x2 (d17219 v h) (neg2 b74) b17 b187 (neg2 b189)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b42 : ¬ v 42 := u4x1 h.g8.c701 (neg2 b41) (neg2 b49) (neg2 b50)
  have b4 : ¬ v 4 := u4x1 h.g3.c309 (neg2 b3) (neg2 b49) (neg2 b50)
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b194 : ¬ v 194 := u5x1 (d16894 v h) b90 b190 b192 b193
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b57 : ¬ v 57 := u16x0 (d17596 v h) b194 b230 (neg2 b50) (neg2 b49) b80 (neg2 b84) (neg2 b106) (neg2 b101) (neg2 b74) b76 (neg2 b33) (neg2 b6) b158 b73 (neg2 b3)
  have b46 : v 46 := u5x2 h.g18.c2270 b43 b73 (neg2 b87) b76
  have b8 : ¬ v 8 := u6x2 (d9847 v h) b57 (neg2 b189) (neg2 b168) (neg2 b6) (neg2 b163)
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  exact u5x5 h.g11.c1237 b8 (neg2 b69) b12 b79 b80

theorem d17876 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 75 ∨ ¬ v 57 ∨ v 76 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  exact u5x5 h.g14.c1698 b27 b73 b30 b75 b76

theorem d17877 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 57 ∨ ¬ v 235 ∨ v 41 ∨ ¬ v 261 ∨ ¬ v 163 ∨ v 272 ∨ ¬ v 189 ∨ v 112 ∨ v 76 ∨ ¬ v 6 ∨ v 111 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b49 : ¬ v 49 := u7x0 (d16681 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b12 : ¬ v 12 := u7x1 (d17816 v h) (neg2 b57) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b25 : ¬ v 25 := u7x0 (d17876 v h) b75 (neg2 b57) b76 (neg2 b6) b73 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b52 : v 52 := u7x0 (d9341 v h) (neg2 b240) b379 b323 b295 b351 (neg2 b168)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b28 : ¬ v 28 := u4x1 h.g6.c574 (neg2 b27) (neg2 b51) (neg2 b52)
  have b314 : v 314 := u6x4 (d16982 v h) (neg2 b240) b28 b315 (neg2 b78) b313
  exact u3x3 h.g49.c6872 (neg2 b314) (neg2 b168) b28

theorem d17878 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 76 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b189 : v 189 := u7x0 (d17871 v h) (neg2 b74) b76 (neg2 b6) b17 (neg2 b3) b18
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b41 : ¬ v 41 := u7x0 (d17875 v h) (neg2 b74) b76 (neg2 b6) b17 (neg2 b3) b18
  have b235 : v 235 := u4x1 (d8014 v h) b17 b41 (neg2 b189)
  have b57 : v 57 := u4x1 (d8016 v h) b41 (neg2 b189) b17
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b75 : v 75 := u14x0 (d17877 v h) (neg2 b57) (neg2 b235) b41 (neg2 b261) (neg2 b163) b272 (neg2 b189) b112 b76 (neg2 b6) b111 b73 (neg2 b3)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b33 : v 33 := u5x1 (d17777 v h) (neg2 b75) (neg2 b189) (neg2 b74) b17
  have b188 : v 188 := u5x2 (d17219 v h) (neg2 b74) b17 b187 (neg2 b189)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b80 : ¬ v 80 := u3x1 h.g28.c3685 (neg2 b188) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b5 : v 5 := u6x5 (d9448 v h) b35 (neg2 b163) b17 (neg2 b235) b59
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b96 : ¬ v 96 := u11x3 (d14801 v h) (neg2 b3) (neg2 b6) (neg2 b57) b80 (neg2 b84) b76 (neg2 b75) (neg2 b74) (neg2 b33) b73
  have b374 : v 374 := u5x3 (d17087 v h) b35 (neg2 b235) (neg2 b84) b373
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b194 : ¬ v 194 := u3x1 h.g55.c7367 (neg2 b374) b34
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  exact u16x16 (d17596 v h) (neg2 b57) b194 b230 (neg2 b50) (neg2 b49) b80 (neg2 b84) (neg2 b106) (neg2 b101) (neg2 b74) b76 (neg2 b33) (neg2 b6) b158 b73 (neg2 b3)

theorem d17879 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 76 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : ¬ v 74 := u6x0 (d17878 v h) b76 (neg2 b6) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u7x2 (d17864 v h) (neg2 b6) b76 b189 b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b153 : v 153 := u6x2 (d17513 v h) (neg2 b6) (neg2 b33) b189 (neg2 b70) (neg2 b3)
  have b57 : ¬ v 57 := u6x1 (d14817 v h) b76 b73 (neg2 b3) b74 (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b49 : v 49 := u4x2 (d8010 v h) b57 (neg2 b153) b17
  have b55 : ¬ v 55 := u4x3 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  exact u5x5 h.g19.c2580 b51 b73 b74 b55 b76

theorem d17880 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 27 ∨ ¬ v 168 ∨ ¬ v 163 ∨ ¬ v 189 ∨ ¬ v 70 ∨ v 25 ∨ v 74 ∨ v 76 ∨ ¬ v 6 ∨ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b57 : v 57 := u6x0 (d9847 v h) (neg2 b189) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b41 : ¬ v 41 := u7x0 (d16713 v h) b74 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b240 : ¬ v 240 := u6x0 (d16982 v h) b28 b315 (neg2 b78) b314 b313
  exact u4x4 (d8041 v h) b240 b25 b41 (neg2 b189)

theorem d17881 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u6x0 (d17878 v h) b76 (neg2 b6) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b25 : ¬ v 25 := u6x0 (d17857 v h) b74 (neg2 b6) b76 b17 (neg2 b3)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b189 : v 189 := u6x0 (d17879 v h) b76 (neg2 b6) b17 (neg2 b3) b18
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b80 : v 80 := u13x0 (d17880 v h) (neg2 b27) (neg2 b168) (neg2 b163) (neg2 b189) (neg2 b70) b25 b74 b76 (neg2 b6) b79 b73 (neg2 b3)
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b33 : v 33 := u6x4 (d17590 v h) (neg2 b80) b187 b115 b25 (neg2 b189)
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b49 : v 49 := u4x3 (d17109 v h) b116 b115 (neg2 b90)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  exact u4x4 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d17882 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 80 ∨ ¬ v 8 ∨ v 78 ∨ ¬ v 41 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b57)
  exact u5x5 h.g21.c3034 b60 b61 b78 b79 b80

theorem d17883 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 36 ∨ v 198 ∨ ¬ v 35 ∨ v 5 ∨ v 78 ∨ ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 21 ∨ ¬ v 115 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 79 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b37 : v 37 := u5x1 h.g17.c2062 b36 b78 (neg2 b83) b80
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b57 : ¬ v 57 := u7x0 (d17882 v h) b80 (neg2 b8) b78 (neg2 b41) b79 (neg2 b3)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b199 : v 199 := u8x2 (d15844 v h) b42 b234 (neg2 b26) b18 b127 b233 (neg2 b25)
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b197 : v 197 := u5x4 (d17224 v h) b5 b196 (neg2 b199) b198
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d17884 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 41 ∨ v 33 ∨ ¬ v 74 ∨ v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b198 : ¬ v 198 := u7x0 (d13128 v h) (neg2 b21) b67 (neg2 b6) b5 (neg2 b76) b66
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b80 : v 80 := u15x0 (d17883 v h) b36 b198 (neg2 b35) b5 b78 (neg2 b25) (neg2 b41) (neg2 b21) (neg2 b115) (neg2 b74) (neg2 b76) b79 (neg2 b3) b18
  have b30 : v 30 := u5x2 h.g14.c1699 b27 b73 b75 (neg2 b80)
  have b120 : ¬ v 120 := u11x1 (d17670 v h) (neg2 b41) (neg2 b30) (neg2 b26) (neg2 b25) b75 (neg2 b6) (neg2 b106) (neg2 b101) b73 (neg2 b3)
  have b34 : ¬ v 34 := u7x2 (d9148 v h) (neg2 b30) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  exact u2x2 (d12718 v h) b261 b158

theorem d17885 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 66 ∨ ¬ v 35 ∨ v 80 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 41 ∨ v 33 ∨ ¬ v 21 ∨ ¬ v 83 ∨ v 75 ∨ ¬ v 6 ∨ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b38 : ¬ v 38 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b36 : v 36 := u5x0 h.g17.c2023 b77 b38 b79 b80
  have b48 : v 48 := u5x4 h.g18.c2269 b43 b73 b46 b75
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b40 : ¬ v 40 := u4x1 h.g7.c638 (neg2 b36) (neg2 b44) (neg2 b48)
  exact u5x5 h.g15.c1821 b33 b37 b66 (neg2 b83) b40

theorem d17886 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 80 ∨ ¬ v 41 ∨ v 33 ∨ ¬ v 74 ∨ v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u9x0 (d17884 v h) (neg2 b41) b33 (neg2 b74) b189 (neg2 b6) b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b5 : ¬ v 5 := u13x3 (d17815 v h) (neg2 b35) b151 b67 (neg2 b110) (neg2 b27) (neg2 b69) (neg2 b74) (neg2 b6) b189 b79 b17 (neg2 b3)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b68 : v 68 := u7x1 (d17793 v h) b67 (neg2 b35) b66 (neg2 b27) (neg2 b6) (neg2 b3)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b26 : ¬ v 26 := u9x0 (d17786 v h) b153 b67 (neg2 b35) (neg2 b11) b25 (neg2 b27) (neg2 b2) b189
  have b12 : ¬ v 12 := u15x0 (d17885 v h) b66 (neg2 b35) b80 (neg2 b20) b77 (neg2 b41) b33 (neg2 b21) (neg2 b83) b75 (neg2 b6) b79 b73 (neg2 b3)
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b7 : v 7 := u5x0 h.g38.c4926 b36 b44 b189 b225
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b40 : ¬ v 40 := u4x3 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35)
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b27) (neg2 b32)
  exact u5x5 h.g44.c6208 b16 b40 b158 b194 b230

theorem d17887 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 80 ∨ ¬ v 41 ∨ v 33 ∨ ¬ v 74 ∨ v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b35 : ¬ v 35 := u10x0 (d17886 v h) b80 (neg2 b41) b33 (neg2 b74) b189 (neg2 b6) b17 (neg2 b3) b18
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u9x0 (d17884 v h) (neg2 b41) b33 (neg2 b74) b189 (neg2 b6) b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b88 : ¬ v 88 := u5x4 h.g18.c2268 b43 b73 b46 b75
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b44)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b10 : ¬ v 10 := u4x0 h.g3.c275 (neg2 b12) (neg2 b37) (neg2 b38)
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d17888 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 41 ∨ v 33 ∨ ¬ v 74 ∨ v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u9x0 (d17884 v h) (neg2 b41) b33 (neg2 b74) b189 (neg2 b6) b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b35 : ¬ v 35 := u10x0 (d17886 v h) b80 (neg2 b41) b33 (neg2 b74) b189 (neg2 b6) b17 (neg2 b3) b18
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b19 : ¬ v 19 := u6x0 (d17833 v h) (neg2 b5) b153 (neg2 b21) (neg2 b20) b189
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b12 : ¬ v 12 := u10x0 (d17887 v h) b80 (neg2 b41) b33 (neg2 b74) b189 (neg2 b6) b17 (neg2 b3) b18
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b46 : v 46 := u5x2 h.g18.c2348 b44 b77 b79 b80
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b9 : v 9 := u7x1 (d9533 v h) b225 (neg2 b21) b189 b153 (neg2 b20) b7
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b16 : ¬ v 16 := u8x0 (d13048 v h) b189 b225 (neg2 b36) (neg2 b8) b153 (neg2 b6) (neg2 b5)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b40 : v 40 := u5x4 h.g15.c1821 b33 b37 b66 (neg2 b83)
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b24 : ¬ v 24 := u4x1 h.g5.c414 (neg2 b20) (neg2 b36) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  exact u6x6 (d16973 v h) (neg2 b256) b24 b310 (neg2 b74) b311 b309

theorem d17889 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 12 ∨ ¬ v 41 ∨ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b48 : v 48 := u5x4 h.g18.c2269 b43 b73 b46 b75
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g8.c735 (neg2 b41) (neg2 b48) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  exact u5x5 h.g21.c2919 b59 b73 b62 b75 b64

theorem d17890 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 8 ∨ v 234 ∨ ¬ v 29 ∨ ¬ v 110 ∨ ¬ v 41 ∨ v 153 ∨ v 33 ∨ ¬ v 21 ∨ ¬ v 106 ∨ ¬ v 69 ∨ v 75 ∨ ¬ v 115 ∨ ¬ v 74 ∨ v 189 ∨ ¬ v 6 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b5 : ¬ v 5 := u13x3 (d17815 v h) (neg2 b35) b151 b67 (neg2 b110) (neg2 b27) (neg2 b69) (neg2 b74) (neg2 b6) b189 b79 b17 (neg2 b3)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b40 : v 40 := u5x4 h.g15.c1821 b33 b37 b66 (neg2 b83)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b12 : v 12 := u5x2 h.g12.c1266 b8 b10 b79 b16
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b57 : ¬ v 57 := u7x0 (d17889 v h) (neg2 b12) (neg2 b41) b75 (neg2 b6) b73 (neg2 b3)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b199 : v 199 := u5x3 h.g42.c5603 b22 b127 b46 b235
  have b54 : v 54 := u5x3 h.g42.c5609 b22 b127 b46 b235
  have b51 : ¬ v 51 := u4x2 h.g3.c324 (neg2 b6) (neg2 b12) (neg2 b54)
  have b49 : ¬ v 49 := u4x2 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b54)
  have b163 : ¬ v 163 := u6x4 (d8405 v h) (neg2 b68) (neg2 b199) b43 b51 b5
  exact u4x4 (d8001 v h) b49 b57 b163 b17

theorem d17891 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 234 ∨ v 239 ∨ v 203 ∨ v 167 ∨ ¬ v 29 ∨ ¬ v 110 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 41 ∨ v 153 ∨ v 33 ∨ ¬ v 21 ∨ ¬ v 106 ∨ ¬ v 69 ∨ v 75 ∨ ¬ v 115 ∨ ¬ v 74 ∨ v 189 ∨ ¬ v 6 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : ¬ v 35 := u19x0 (d17890 v h) b8 b234 (neg2 b29) (neg2 b110) (neg2 b41) b153 b33 (neg2 b21) (neg2 b106) (neg2 b69) b75 (neg2 b115) (neg2 b74) b189 (neg2 b6) b79 b17 (neg2 b3)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b240 : ¬ v 240 := u6x2 (d17286 v h) b8 (neg2 b69) b239 b238 b237
  have b168 : ¬ v 168 := u6x2 (d17181 v h) b8 (neg2 b69) b167 b165 b166
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  exact u4x4 (d17376 v h) b25 b271 b272 b270

theorem d17892 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 20 ∨ v 153 ∨ ¬ v 21 ∨ v 189 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d17893 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 27 ∨ ¬ v 20 ∨ v 153 ∨ ¬ v 21 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : ¬ v 35 := u9x0 (d17892 v h) (neg2 b8) (neg2 b29) (neg2 b27) (neg2 b20) b153 (neg2 b21) b189 (neg2 b6)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  exact u7x7 (d9533 v h) b225 b9 (neg2 b21) b189 b153 (neg2 b20) b7

theorem d17894 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 33 ∨ ¬ v 74 ∨ v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u9x0 (d17884 v h) (neg2 b41) b33 (neg2 b74) b189 (neg2 b6) b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b80 : v 80 := u9x0 (d17888 v h) (neg2 b41) b33 (neg2 b74) b189 (neg2 b6) b17 (neg2 b3) b18
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b8 : v 8 := u23x0 (d17891 v h) b234 b239 b203 b167 (neg2 b29) (neg2 b110) (neg2 b20) b25 (neg2 b41) b153 b33 (neg2 b21) (neg2 b106) (neg2 b69) b75 (neg2 b115) (neg2 b74) b189 (neg2 b6) b79 b17 (neg2 b3)
  exact u8x8 (d17893 v h) (neg2 b8) (neg2 b29) (neg2 b6) (neg2 b27) (neg2 b20) b153 (neg2 b21) b189

theorem d17895 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 163 ∨ v 161 ∨ v 85 ∨ ¬ v 74 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d17896 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 19 ∨ v 153 ∨ ¬ v 21 ∨ v 67 ∨ ¬ v 83 ∨ ¬ v 106 ∨ v 75 ∨ ¬ v 101 ∨ v 189 ∨ ¬ v 6 ∨ v 111 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b68 : v 68 := u7x1 (d13130 v h) (neg2 b19) (neg2 b21) b67 (neg2 b6) b5 b66
  have b80 : v 80 := u5x4 h.g17.c2062 b36 b37 b78 (neg2 b83)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b30 : v 30 := u5x2 h.g14.c1699 b27 b73 b75 (neg2 b80)
  exact u4x4 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26) (neg2 b30)

theorem d17897 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 74 ∨ v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b41 : ¬ v 41 := u8x0 (d17894 v h) b33 (neg2 b74) b189 (neg2 b6) b17 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b19 : v 19 := u6x0 (d17895 v h) (neg2 b163) b161 b85 (neg2 b74) (neg2 b76)
  have b27 : v 27 := u13x0 (d17896 v h) (neg2 b19) b153 (neg2 b21) b67 (neg2 b83) (neg2 b106) b75 (neg2 b101) b189 (neg2 b6) b111 b73
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b5 : ¬ v 5 := u6x1 (d17833 v h) (neg2 b19) b153 (neg2 b21) (neg2 b20) b189
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b40 : ¬ v 40 := u4x3 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35)
  exact u5x5 h.g15.c1821 b33 b37 b66 (neg2 b83) b40

theorem d17898 (v : Nat → Prop) (h : Inputs v) : v 110 ∨ ¬ v 5 ∨ ¬ v 101 ∨ ¬ v 6 ∨ v 111 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : ¬ v 110 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d17899 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 41 ∨ ¬ v 33 ∨ v 189 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b5 : v 5 := u5x0 h.g36.c4682 b35 b43 b189 b225
  have b40 : ¬ v 40 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b33)
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  exact u5x5 h.g44.c6145 b15 b40 b48 b189 b225

theorem d17900 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 33 ∨ ¬ v 69 ∨ v 189 ∨ ¬ v 6 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b5 : v 5 := u5x0 h.g36.c4682 b35 b43 b189 b225
  have b12 : ¬ v 12 := u7x0 (d17868 v h) (neg2 b41) (neg2 b5) (neg2 b33) b189 (neg2 b6) (neg2 b3)
  have b16 : ¬ v 16 := u6x0 (d17899 v h) (neg2 b41) (neg2 b33) b189 (neg2 b6) (neg2 b3)
  have b8 : v 8 := u5x0 h.g11.c1239 (neg2 b69) b12 b79 b16
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  exact u5x5 h.g38.c4926 b7 b36 b44 b189 b225

theorem d17901 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b33 : v 33 := u7x0 (d17897 v h) (neg2 b74) b189 (neg2 b6) b17 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b41 : ¬ v 41 := u7x0 (d17900 v h) (neg2 b33) (neg2 b69) b189 (neg2 b6) b79 (neg2 b3)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b8 : ¬ v 8 := u6x0 (d17403 v h) (neg2 b33) (neg2 b6) b153 b189 (neg2 b3)
  have b14 : ¬ v 14 := u6x0 (d17404 v h) (neg2 b33) (neg2 b6) b153 b189 (neg2 b3)
  have b16 : ¬ v 16 := u6x0 (d17512 v h) (neg2 b6) (neg2 b33) b153 b189 (neg2 b3)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b12 : v 12 := u5x2 h.g11.c1245 b8 (neg2 b69) b14 b16
  have b38 : ¬ v 38 := u4x3 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d17903 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 35 ∨ v 153 ∨ ¬ v 21 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b11 : ¬ v 11 := u6x2 (d16879 v h) (neg2 b22) (neg2 b21) b189 b153 (neg2 b19)
  have b38 : ¬ v 38 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d17905 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 8 ∨ v 33 ∨ v 43 ∨ ¬ v 41 ∨ v 106 ∨ v 189 ∨ ¬ v 76 ∨ ¬ v 6 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b69 : ¬ v 69 := u3x1 h.g25.c3460 (neg2 b154) b4
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b198 : ¬ v 198 := u7x0 (d13128 v h) (neg2 b21) b67 (neg2 b6) b5 (neg2 b76) b66
  have b19 : ¬ v 19 := u6x0 (d17903 v h) (neg2 b22) (neg2 b35) b153 (neg2 b21) b189
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b235 : ¬ v 235 := u8x5 (d9385 v h) b17 b19 b310 b338 b366 (neg2 b199) b5
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b196 : v 196 := u6x2 (d17231 v h) (neg2 b85) b43 (neg2 b199) b198 b197
  have b230 : ¬ v 230 := u6x0 (d17075 v h) b18 b367 b365 (neg2 b76) b366
  have b256 : v 256 := u5x0 (d17069 v h) b367 b365 (neg2 b76) b366
  have b252 : v 252 := u5x0 (d17020 v h) b337 b338 b339 (neg2 b75)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b86 : ¬ v 86 := u3x1 h.g28.c3737 (neg2 b196) b43
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b24 : v 24 := u6x1 (d17023 v h) (neg2 b256) b337 b338 b339 (neg2 b75)
  have b23 : v 23 := u6x1 (d17070 v h) (neg2 b252) b367 b365 (neg2 b76) b366
  have b49 : v 49 := u4x3 (d17109 v h) b116 b115 (neg2 b90)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b52 : ¬ v 52 := u4x3 h.g8.c703 (neg2 b41) (neg2 b44) (neg2 b49)
  have b163 : ¬ v 163 := u5x1 (d17168 v h) b5 b161 b162 b160
  have b20 : v 20 := u5x0 h.g39.c5022 b127 b163 b52 b235
  have b46 : ¬ v 46 := u4x3 h.g5.c440 (neg2 b20) (neg2 b22) (neg2 b44)
  have b48 : ¬ v 48 := u4x3 h.g5.c442 (neg2 b20) (neg2 b24) (neg2 b44)
  have b47 : ¬ v 47 := u4x3 h.g5.c441 (neg2 b20) (neg2 b23) (neg2 b44)
  exact u5x5 h.g18.c2275 b43 b73 b46 b47 b48

theorem d17906 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 8 ∨ v 33 ∨ ¬ v 41 ∨ v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b74 : ¬ v 74 := u6x0 (d17901 v h) b189 (neg2 b6) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b35 : ¬ v 35 := u11x0 (d17905 v h) b8 b33 b43 (neg2 b41) b106 b189 (neg2 b76) (neg2 b6) b17 b18
  have b5 : v 5 := u5x0 h.g36.c4682 b35 b43 b189 b225
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b78 : ¬ v 78 := u14x0 (d17488 v h) b156 b120 b115 (neg2 b27) b101 b118 b116 (neg2 b76) b153 b189 (neg2 b70) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1437 b77 b78 b79 (neg2 b76)
  have b16 : v 16 := u5x4 h.g11.c1194 b8 b77 b78 b79
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b47 : v 47 := u5x3 h.g18.c2257 b43 b73 b74 b48
  have b44 : v 44 := u5x0 h.g18.c2332 b77 b78 b79 b48
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b23 : ¬ v 23 := u4x1 h.g5.c441 (neg2 b20) (neg2 b44) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c133 (neg2 b7) (neg2 b44) (neg2 b47)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  exact u6x6 (d15274 v h) (neg2 b76) b250 b214 b178 b23 b13

theorem d17907 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 199 ∨ ¬ v 85 ∨ v 196 ∨ v 43 ∨ ¬ v 75 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  exact u6x6 (d17231 v h) (neg2 b85) b43 b196 (neg2 b199) b198 b197

theorem d17908 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 25 ∨ v 35 ∨ v 33 ∨ ¬ v 41 ∨ v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b5 : v 5 := u5x0 h.g36.c4682 b35 b43 b189 b225
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u6x0 (d17901 v h) b189 (neg2 b6) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b196 : ¬ v 196 := u3x0 h.g28.c3736 (neg2 b82) b35
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b69 : ¬ v 69 := u3x1 h.g25.c3460 (neg2 b154) b4
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b19 : v 19 := u7x0 (d17907 v h) (neg2 b199) (neg2 b85) b196 b43 (neg2 b75) (neg2 b76)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b19) (neg2 b22)
  have b11 : ¬ v 11 := u6x2 (d16879 v h) (neg2 b22) (neg2 b21) b189 b153 (neg2 b19)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d17909 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 25 ∨ v 27 ∨ v 8 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 70 ∨ v 74 ∨ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b80 : v 80 := u5x4 h.g11.c1228 b8 (neg2 b69) (neg2 b70) b79
  have b16 : v 16 := u5x4 h.g11.c1230 b8 (neg2 b69) (neg2 b70) b79
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  exact u5x5 h.g18.c2257 b43 b73 b74 b47 b48

theorem d17910 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 22 ∨ v 26 ∨ v 27 ∨ ¬ v 5 ∨ v 8 ∨ v 153 ∨ ¬ v 21 ∨ ¬ v 34 ∨ v 156 ∨ v 228 ∨ v 192 ∨ ¬ v 70 ∨ ¬ v 107 ∨ v 189 ∨ v 193 ∨ v 157 ∨ v 229 ∨ ¬ v 6 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : v 77 := u6x2 (d15295 v h) b80 (neg2 b107) b27 (neg2 b5) (neg2 b6)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b21) (neg2 b22)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d17911 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 8 ∨ v 33 ∨ ¬ v 41 ∨ v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b27 : ¬ v 27 := u9x0 (d17906 v h) b8 b33 (neg2 b41) b189 (neg2 b6) b17 (neg2 b3) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b74 : ¬ v 74 := u6x0 (d17901 v h) b189 (neg2 b6) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b35 : ¬ v 35 := u11x0 (d17905 v h) b8 b33 b43 (neg2 b41) b106 b189 (neg2 b76) (neg2 b6) b17 b18
  have b5 : v 5 := u5x0 h.g36.c4682 b35 b43 b189 b225
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b26 : ¬ v 26 := u10x0 (d17908 v h) (neg2 b25) b35 b33 (neg2 b41) b189 (neg2 b6) b17 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b69 : ¬ v 69 := u11x0 (d17909 v h) (neg2 b25) b27 b8 b43 (neg2 b41) (neg2 b70) b74 b79 b73 (neg2 b3)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b80 : v 80 := u20x0 (d17910 v h) (neg2 b22) b26 b27 (neg2 b5) b8 b153 (neg2 b21) (neg2 b34) b156 b228 b192 (neg2 b70) (neg2 b107) b189 b193 b157 b229 (neg2 b6) b79
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b48 : v 48 := u5x4 h.g18.c2257 b43 b73 b74 b47
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b77 : v 77 := u5x1 h.g11.c1200 b8 b78 b14 b16
  have b10 : v 10 := u5x1 h.g12.c1254 b8 b78 b14 b16
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b4 : v 4 := u9x1 (d15426 v h) b18 (neg2 b80) b101 b118 b111 b26 b27 b154
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d17912 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 33 ∨ ¬ v 41 ∨ v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u6x0 (d17901 v h) b189 (neg2 b6) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b35 : ¬ v 35 := u11x0 (d17905 v h) b8 b33 b43 (neg2 b41) b106 b189 (neg2 b76) (neg2 b6) b17 b18
  have b5 : v 5 := u5x0 h.g36.c4682 b35 b43 b189 b225
  have b27 : ¬ v 27 := u9x0 (d17906 v h) b8 b33 (neg2 b41) b189 (neg2 b6) b17 (neg2 b3) b18
  have b25 : ¬ v 25 := u9x0 (d17911 v h) b8 b33 (neg2 b41) b189 (neg2 b6) b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b59 : ¬ v 59 := u6x3 (d14898 v h) b79 b78 (neg2 b6) b77 (neg2 b5)
  have b16 : v 16 := u5x4 h.g11.c1194 b8 b77 b78 b79
  have b51 : v 51 := u5x3 h.g38.c4852 b27 b35 b43 b59
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b56 : ¬ v 56 := u4x3 h.g3.c326 (neg2 b6) (neg2 b16) (neg2 b51)
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b52 : v 52 := u5x0 h.g20.c2657 b77 b78 b79 b56
  exact u4x4 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51) (neg2 b52)

theorem d17913 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 44 ∨ ¬ v 8 ∨ v 118 ∨ v 153 ∨ ¬ v 21 ∨ ¬ v 34 ∨ ¬ v 82 ∨ ¬ v 75 ∨ ¬ v 70 ∨ v 189 ∨ ¬ v 76 ∨ ¬ v 6 ∨ v 111 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b110 : ¬ v 110 := u3x0 h.g22.c3172 (neg2 b82) b36
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b69 : ¬ v 69 := u3x1 h.g25.c3460 (neg2 b154) b4
  have b112 : v 112 := u5x4 (d17371 v h) (neg2 b85) b44 b110 b111
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b20 : v 20 := u3x2 h.g22.c3187 (neg2 b112) (neg2 b76)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  exact u4x4 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37) (neg2 b38)

theorem d17914 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 41 ∨ v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u6x0 (d17901 v h) b189 (neg2 b6) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b8 : v 8 := u8x0 (d17912 v h) b33 (neg2 b41) b189 (neg2 b6) b17 (neg2 b3) b18
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b35 : ¬ v 35 := u15x0 (d17913 v h) b44 (neg2 b8) b118 b153 (neg2 b21) (neg2 b34) (neg2 b82) (neg2 b75) (neg2 b70) b189 (neg2 b76) (neg2 b6) b111 b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3736 (neg2 b82) b35
  have b5 : v 5 := u5x0 h.g36.c4682 b35 b43 b189 b225
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b69 : ¬ v 69 := u3x1 h.g25.c3460 (neg2 b154) b4
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b19 : v 19 := u7x0 (d17907 v h) (neg2 b199) (neg2 b85) b196 b43 (neg2 b75) (neg2 b76)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b11 : ¬ v 11 := u6x2 (d16879 v h) (neg2 b22) (neg2 b21) b189 b153 (neg2 b19)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37) (neg2 b38)

theorem d17915 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u6x0 (d17901 v h) b189 (neg2 b6) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b153 : v 153 := u6x2 (d17513 v h) (neg2 b6) (neg2 b33) b189 (neg2 b70) (neg2 b3)
  exact u7x7 (d17580 v h) (neg2 b76) b151 b115 (neg2 b33) (neg2 b153) b17 b18

theorem d17916 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u6x0 (d17901 v h) b189 (neg2 b6) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b33 : ¬ v 33 := u6x0 (d17915 v h) b189 (neg2 b6) b17 (neg2 b3) b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b41 : ¬ v 41 := u7x1 (d17914 v h) b33 b189 (neg2 b6) b17 (neg2 b3) b18
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b4 : v 4 := u6x0 (d16881 v h) (neg2 b70) (neg2 b122) b121 b120 b118
  exact u6x6 (d17395 v h) (neg2 b4) (neg2 b2) (neg2 b34) (neg2 b6) b153 b189

theorem d17917 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 33 ∨ ¬ v 189 ∨ ¬ v 76 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b187 : v 187 := u5x3 (d17219 v h) (neg2 b74) b17 b188 (neg2 b189)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g28.c3678 (neg2 b187) (neg2 b83) b33

theorem d17918 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 189 ∨ ¬ v 76 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u5x0 (d17917 v h) b33 (neg2 b189) (neg2 b76) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b82 : ¬ v 82 := u5x1 (d17221 v h) b33 b188 b187 (neg2 b189)
  exact u3x3 (d17104 v h) b82 b116 b115

theorem d17919 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 41 ∨ ¬ v 6 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b189 : v 189 := u5x0 (d17916 v h) (neg2 b6) b17 (neg2 b3) b18
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b187 : v 187 := u5x3 (d17219 v h) (neg2 b74) b17 b188 (neg2 b189)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b50 : v 50 := u3x2 h.g23.c3248 (neg2 b120) (neg2 b91)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b42 : ¬ v 42 := u4x1 h.g8.c701 (neg2 b41) (neg2 b49) (neg2 b50)
  have b4 : ¬ v 4 := u4x1 h.g3.c309 (neg2 b3) (neg2 b49) (neg2 b50)
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b5 : v 5 := u5x0 h.g36.c4670 b35 b153 b51 b225
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b194 : ¬ v 194 := u5x1 (d16894 v h) b90 b190 b192 b193
  have b110 : v 110 := u5x0 (d17898 v h) (neg2 b5) (neg2 b101) (neg2 b6) b111
  have b19 : v 19 := u6x0 (d17895 v h) (neg2 b163) b161 b85 (neg2 b74) (neg2 b76)
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  exact u4x4 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36) (neg2 b37)

theorem d17920 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ ¬ v 33 ∨ ¬ v 189 ∨ v 188 ∨ v 116 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b49 : v 49 := u4x3 (d17109 v h) b116 b115 (neg2 b90)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  exact u4x4 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d17921 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 17 ∨ v 18 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b76 : v 76 := u5x0 (d17881 v h) (neg2 b6) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b189 : v 189 := u5x0 (d17916 v h) (neg2 b6) b17 (neg2 b3) b18
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b106 : v 106 := u7x0 (d17920 v h) (neg2 b33) (neg2 b189) b188 b116 b17 b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b187 : v 187 := u5x3 (d17219 v h) (neg2 b74) b17 b188 (neg2 b189)
  have b41 : ¬ v 41 := u6x1 (d17919 v h) (neg2 b74) (neg2 b6) b17 (neg2 b3) b18
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b235 : v 235 := u4x1 (d8014 v h) b17 b41 (neg2 b189)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b19 : v 19 := u6x0 (d17895 v h) (neg2 b163) b161 b85 (neg2 b74) (neg2 b76)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b144 : ¬ v 144 := u4x0 (d14904 v h) (neg2 b261) (neg2 b5) (neg2 b6)
  have b351 : v 351 := u5x3 (d17049 v h) (neg2 b235) b51 (neg2 b91) b352
  exact u2x2 h.g53.c7175 (neg2 b351) b144

theorem d17922 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 34 ∨ v 26 ∨ ¬ v 11 ∨ ¬ v 168 ∨ v 77 ∨ ¬ v 27 ∨ v 132 ∨ v 8 ∨ ¬ v 35 ∨ ¬ v 122 ∨ v 153 ∨ v 46 ∨ ¬ v 43 ∨ ¬ v 2 ∨ v 189 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b240 : ¬ v 240 := u5x0 (d14929 v h) b36 b8 (neg2 b168) b34
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b50 : v 50 := u5x3 h.g36.c4579 b26 (neg2 b122) b42 b240
  have b30 : ¬ v 30 := u4x1 h.g6.c520 (neg2 b27) (neg2 b35) (neg2 b38)
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  exact u5x5 h.g42.c5690 b30 b132 b46 b54 b240

theorem d17923 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 11 ∨ v 25 ∨ ¬ v 78 ∨ ¬ v 35 ∨ v 228 ∨ v 226 ∨ v 192 ∨ v 190 ∨ v 153 ∨ ¬ v 43 ∨ ¬ v 12 ∨ v 67 ∨ ¬ v 74 ∨ v 189 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : ¬ v 26 := u9x0 (d17786 v h) b153 b67 (neg2 b35) (neg2 b11) b25 (neg2 b27) (neg2 b2) b189
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b10 : v 10 := u5x0 h.g40.c5251 b37 b45 b194 b230
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d17924 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 35 ∨ v 228 ∨ v 192 ∨ v 57 ∨ v 46 ∨ v 49 ∨ ¬ v 43 ∨ v 75 ∨ v 67 ∨ ¬ v 74 ∨ v 76 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b153 : ¬ v 153 := u4x1 (d8010 v h) b57 b49 b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b110 : v 110 := u5x2 (d17373 v h) b8 (neg2 b69) b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b25 : ¬ v 25 := u8x2 (d17778 v h) (neg2 b27) b75 b6 b76 (neg2 b69) b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b5 : ¬ v 5 := u8x3 (d17795 v h) b153 b67 (neg2 b35) (neg2 b78) b25 (neg2 b27) b189
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b26 : ¬ v 26 := u9x0 (d17786 v h) b153 b67 (neg2 b35) (neg2 b11) b25 (neg2 b27) (neg2 b2) b189
  have b80 : ¬ v 80 := u16x0 (d17923 v h) (neg2 b11) b25 (neg2 b78) (neg2 b35) b228 b226 b192 b190 b153 (neg2 b43) (neg2 b12) b67 (neg2 b74) b189 b18
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b34 : v 34 := u17x1 (d17922 v h) b80 b26 (neg2 b11) (neg2 b168) b77 (neg2 b27) b132 b8 (neg2 b35) (neg2 b122) b153 b46 (neg2 b43) (neg2 b2) b189 b79
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  exact u5x5 h.g17.c2023 b36 b77 b38 b79 b80

theorem d17925 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 44 ∨ ¬ v 8 ∨ ¬ v 35 ∨ v 228 ∨ v 226 ∨ v 192 ∨ v 190 ∨ v 153 ∨ v 46 ∨ ¬ v 43 ∨ v 75 ∨ v 67 ∨ ¬ v 74 ∨ v 76 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : ¬ v 7 := u4x0 h.g0.c20 (neg2 b11) (neg2 b8) (neg2 b12)
  have b110 : v 110 := u4x1 (d17369 v h) b7 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b25 : ¬ v 25 := u8x2 (d17778 v h) (neg2 b27) b75 b6 b76 (neg2 b69) b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u16x0 (d17923 v h) (neg2 b11) b25 (neg2 b78) (neg2 b35) b228 b226 b192 b190 b153 (neg2 b43) (neg2 b12) b67 (neg2 b74) b189 b18
  exact u5x5 h.g18.c2348 b44 b77 b46 b79 b80

theorem d17927 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 12 ∨ v 75 ∨ v 112 ∨ ¬ v 106 ∨ v 76 ∨ v 111 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b25 : ¬ v 25 := u4x2 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b30)
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  exact u2x2 (d7927 v h) (neg2 b77) b25

theorem d17928 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 115 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 41 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b27 : v 27 := u9x0 (d17927 v h) (neg2 b12) b75 b112 (neg2 b106) b76 b111 b73 (neg2 b3)
  have b25 : ¬ v 25 := u8x2 (d17778 v h) (neg2 b27) b75 b6 b76 (neg2 b69) b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b43 : v 43 := u7x0 (d16839 v h) b75 b6 b76 (neg2 b69) (neg2 b41) b73
  have b57 : ¬ v 57 := u8x0 (d17709 v h) (neg2 b43) b75 (neg2 b41) b76 b6 b73 (neg2 b3)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b49 : ¬ v 49 := u8x0 (d17712 v h) (neg2 b43) (neg2 b12) b75 (neg2 b41) b76 b73 (neg2 b3)
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b153 : ¬ v 153 := u4x1 (d8010 v h) b57 b49 b17
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b8 : v 8 := u16x0 (d17924 v h) (neg2 b35) b228 b192 b57 b46 b49 (neg2 b43) b75 b67 (neg2 b74) b76 b189 b17 (neg2 b3) b18
  have b5 : ¬ v 5 := u8x3 (d17795 v h) b153 b67 (neg2 b35) (neg2 b78) b25 (neg2 b27) b189
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  exact u19x19 (d17925 v h) (neg2 b11) b44 (neg2 b8) (neg2 b35) b228 b226 b192 b190 b153 b46 (neg2 b43) b75 b67 (neg2 b74) b76 b189 b17 (neg2 b3) b18

theorem d17929 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 156 ∨ v 161 ∨ ¬ v 78 ∨ ¬ v 20 ∨ ¬ v 168 ∨ v 313 ∨ ¬ v 27 ∨ v 246 ∨ v 210 ∨ v 93 ∨ v 89 ∨ v 46 ∨ ¬ v 43 ∨ v 154 ∨ ¬ v 74 ∨ v 6 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b28 : ¬ v 28 := u4x1 h.g6.c546 (neg2 b27) (neg2 b43) (neg2 b44)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b88 : v 88 := u10x0 (d17756 v h) b161 b156 b160 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b315 : v 315 := u5x1 (d16978 v h) b248 (neg2 b78) b314 b313
  exact u2x2 h.g49.c6876 (neg2 b315) b212

theorem d17930 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 161 ∨ ¬ v 20 ∨ ¬ v 168 ∨ v 313 ∨ v 77 ∨ ¬ v 27 ∨ v 246 ∨ v 210 ∨ v 93 ∨ v 89 ∨ v 46 ∨ ¬ v 43 ∨ v 154 ∨ ¬ v 74 ∨ v 6 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b44 : ¬ v 44 := u19x0 (d17929 v h) b156 b161 (neg2 b78) (neg2 b20) (neg2 b168) b313 (neg2 b27) b246 b210 b93 b89 b46 (neg2 b43) b154 (neg2 b74) b6 b17 b18
  have b88 : ¬ v 88 := u5x4 h.g18.c2349 b44 b77 b46 b79
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  have b160 : v 160 := u10x3 (d17756 v h) b88 b161 b156 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  exact u2x2 h.g26.c3499 (neg2 b160) b86

theorem d17931 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 41 ∨ v 118 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b43 : v 43 := u7x0 (d16839 v h) b75 b6 b76 (neg2 b69) (neg2 b41) b73
  have b49 : ¬ v 49 := u8x0 (d17712 v h) (neg2 b43) (neg2 b12) b75 (neg2 b41) b76 b73 (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b57 : ¬ v 57 := u8x0 (d17709 v h) (neg2 b43) b75 (neg2 b41) b76 b6 b73 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b153 : ¬ v 153 := u4x1 (d8010 v h) b57 b49 b17
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b27 : v 27 := u9x0 (d17927 v h) (neg2 b12) b75 b112 (neg2 b106) b76 b111 b73 (neg2 b3)
  have b25 : ¬ v 25 := u8x2 (d17778 v h) (neg2 b27) b75 b6 b76 (neg2 b69) b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b35 : ¬ v 35 := u9x0 (d17928 v h) (neg2 b115) (neg2 b74) b76 (neg2 b41) b189 b17 (neg2 b3) b18
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b156 : v 156 := u19x0 (d17930 v h) b161 (neg2 b20) (neg2 b168) b313 b77 (neg2 b27) b246 b210 b93 b89 b46 (neg2 b43) b154 (neg2 b74) b6 b79 b17 b18
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b4 : ¬ v 4 := u4x0 h.g3.c263 (neg2 b12) (neg2 b34) (neg2 b38)
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b29 : ¬ v 29 := u7x3 (d16599 v h) (neg2 b43) (neg2 b5) (neg2 b27) b72 b70 b71
  exact u5x5 h.g14.c1662 b26 b29 (neg2 b78) b71 b72

theorem d17932 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 35 ∨ ¬ v 116 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 41 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b43 : v 43 := u7x0 (d16839 v h) b75 b6 b76 (neg2 b69) (neg2 b41) b73
  have b49 : ¬ v 49 := u8x0 (d17712 v h) (neg2 b43) (neg2 b12) b75 (neg2 b41) b76 b73 (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b27 : v 27 := u9x0 (d17927 v h) (neg2 b12) b75 b112 (neg2 b106) b76 b111 b73 (neg2 b3)
  have b57 : ¬ v 57 := u8x0 (d17709 v h) (neg2 b43) b75 (neg2 b41) b76 b6 b73 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b153 : ¬ v 153 := u4x1 (d8010 v h) b57 b49 b17
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b25 : ¬ v 25 := u8x2 (d17778 v h) (neg2 b27) b75 b6 b76 (neg2 b69) b17 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b41) (neg2 b44)
  have b28 : ¬ v 28 := u4x1 h.g6.c546 (neg2 b27) (neg2 b43) (neg2 b44)
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b166 : v 166 := u6x5 (d17181 v h) b8 (neg2 b69) (neg2 b168) b167 b165
  have b87 : v 87 := u2x1 h.g26.c3540 (neg2 b166)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  exact u5x5 h.g38.c4989 b8 b36 b158 b194 b230

theorem d17933 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 80 ∨ ¬ v 121 ∨ v 77 ∨ v 43 ∨ v 153 ∨ v 156 ∨ v 154 ∨ ¬ v 74 ∨ v 76 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b87 : ¬ v 87 := u5x3 h.g18.c2270 b43 b73 b46 b76
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b88 : v 88 := u10x0 (d17756 v h) b161 b156 b160 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b42 : v 42 := u3x2 h.g23.c3255 (neg2 b121) (neg2 b88)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b13 : ¬ v 13 := u4x1 h.g1.c124 (neg2 b2) (neg2 b42) (neg2 b47)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  exact u4x4 h.g7.c637 (neg2 b36) (neg2 b39) (neg2 b44) (neg2 b47)

theorem d17934 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 14 ∨ ¬ v 46 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 76 ∨ ¬ v 41 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  exact u5x5 h.g19.c2598 b51 b73 b54 b55 b76

theorem d17935 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ v 153 ∨ ¬ v 35 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 41 ∨ v 118 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b115 : ¬ v 115 := u9x0 (d17931 v h) (neg2 b74) b76 (neg2 b41) b118 b189 b17 (neg2 b3) b18
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b75 : v 75 := u10x0 (d17932 v h) (neg2 b35) (neg2 b116) (neg2 b74) b76 (neg2 b41) b189 b17 (neg2 b3) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b57 : ¬ v 57 := u8x1 (d17678 v h) (neg2 b41) (neg2 b27) (neg2 b25) b76 b6 b73 (neg2 b3)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b26 : ¬ v 26 := u13x0 (d17684 v h) (neg2 b35) (neg2 b41) b230 (neg2 b75) (neg2 b27) (neg2 b25) b118 b6 b70 b17 (neg2 b3) b18
  have b122 : v 122 := u8x0 (d17689 v h) b43 b230 b57 (neg2 b27) (neg2 b25) b6 b17
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b46 : v 46 := u15x0 (d17933 v h) b80 (neg2 b121) b77 b43 b153 b156 b154 (neg2 b74) b76 b189 b6 b79 b17 b18
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b23 : ¬ v 23 := u4x3 h.g2.c217 (neg2 b8) (neg2 b14) (neg2 b20)
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b252 : ¬ v 252 := u4x1 (d17304 v h) b93 b251 b250
  have b49 : ¬ v 49 := u9x0 (d17934 v h) (neg2 b14) (neg2 b46) (neg2 b25) (neg2 b27) b76 (neg2 b41) b73 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b216 : ¬ v 216 := u4x1 (d17256 v h) b89 b214 b215
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b338 : v 338 := u5x2 (d17020 v h) b252 b337 b339 (neg2 b75)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  exact u2x2 h.g51.c7067 (neg2 b338) b180

theorem d17936 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 43 ∨ v 80 ∨ v 77 ∨ v 153 ∨ ¬ v 75 ∨ v 154 ∨ ¬ v 74 ∨ v 76 ∨ v 118 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b121 : ¬ v 121 := u15x2 (d17933 v h) b46 b80 b77 b43 b153 b156 b154 (neg2 b74) b76 b189 b6 b79 b17 b18
  have b23 : ¬ v 23 := u4x1 h.g5.c441 (neg2 b20) (neg2 b44) (neg2 b47)
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  exact u6x6 (d17026 v h) (neg2 b230) b18 b337 b338 b339 (neg2 b75)

theorem d17937 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 8 ∨ ¬ v 46 ∨ v 80 ∨ v 77 ∨ ¬ v 41 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : ¬ v 54 := u4x3 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d17938 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 8 ∨ ¬ v 46 ∨ v 80 ∨ v 77 ∨ ¬ v 41 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  exact u5x5 h.g21.c2998 b60 b77 b62 b79 b80

theorem d17939 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 25 ∨ ¬ v 75 ∨ ¬ v 116 ∨ ¬ v 69 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 41 ∨ v 6 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b23 : ¬ v 23 := u4x3 h.g2.c217 (neg2 b8) (neg2 b14) (neg2 b20)
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b49 : ¬ v 49 := u8x0 (d17937 v h) (neg2 b8) (neg2 b46) b80 b77 (neg2 b41) b79 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b216 : ¬ v 216 := u4x1 (d17256 v h) b89 b214 b215
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b57 : ¬ v 57 := u8x0 (d17938 v h) (neg2 b8) (neg2 b46) b80 b77 (neg2 b41) b79 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b252 : ¬ v 252 := u4x1 (d17304 v h) b93 b251 b250
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b338 : v 338 := u5x2 (d17020 v h) b252 b337 b339 (neg2 b75)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b180 : v 180 := u2x1 h.g51.c7067 (neg2 b338)
  exact u3x3 h.g45.c6477 (neg2 b266) (neg2 b180) b23

theorem d17940 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 153 ∨ ¬ v 35 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 41 ∨ v 118 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b115 : ¬ v 115 := u9x0 (d17931 v h) (neg2 b74) b76 (neg2 b41) b118 b189 b17 (neg2 b3) b18
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b75 : v 75 := u10x0 (d17932 v h) (neg2 b35) (neg2 b116) (neg2 b74) b76 (neg2 b41) b189 b17 (neg2 b3) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u12x0 (d17935 v h) (neg2 b27) b153 (neg2 b35) (neg2 b74) b76 (neg2 b41) b118 b189 b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b46 : ¬ v 46 := u12x0 (d17939 v h) b25 (neg2 b75) (neg2 b116) (neg2 b69) (neg2 b74) b76 (neg2 b41) b6 b79 b17 (neg2 b3)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b43 : v 43 := u15x1 (d17936 v h) b46 b80 b77 b153 (neg2 b75) b154 (neg2 b74) b76 b118 b189 b6 b79 b17 b18
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b44)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b88 : v 88 := u10x0 (d17756 v h) b161 b156 b160 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b47 : v 47 := u5x3 h.g17.c2229 b42 b45 b70 (neg2 b88)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b31 : ¬ v 31 := u4x1 h.g6.c549 (neg2 b27) (neg2 b43) (neg2 b47)
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  exact u5x5 h.g14.c1587 b25 b29 (neg2 b78) b31 b68

theorem d17941 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 25 ∨ v 27 ∨ v 76 ∨ ¬ v 41 ∨ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b31 : v 31 := u5x3 h.g15.c1704 b27 b73 b30 b76
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d17942 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 25 ∨ v 27 ∨ ¬ v 69 ∨ v 76 ∨ ¬ v 41 ∨ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b12 : v 12 := u5x2 h.g11.c1162 b6 (neg2 b69) b14 b76
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d17943 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 43 ∨ v 44 ∨ ¬ v 26 ∨ ¬ v 8 ∨ ¬ v 77 ∨ ¬ v 7 ∨ v 78 ∨ v 27 ∨ v 153 ∨ ¬ v 21 ∨ ¬ v 35 ∨ ¬ v 84 ∨ v 70 ∨ ¬ v 69 ∨ ¬ v 2 ∨ ¬ v 74 ∨ v 76 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b71 : ¬ v 71 := u5x3 h.g11.c1159 b6 (neg2 b69) b12 b76
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b34 : ¬ v 34 := u7x2 (d9148 v h) (neg2 b30) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b37 : v 37 := u5x1 h.g16.c1898 b34 b70 b71 (neg2 b84)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b23 : ¬ v 23 := u4x1 h.g5.c416 (neg2 b21) (neg2 b37) (neg2 b39)
  have b80 : v 80 := u5x4 h.g18.c2384 b44 b45 b78 b79
  exact u5x5 (d15062 v h) b23 b31 (neg2 b74) (neg2 b80) (neg2 b77)

theorem d17944 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b115 : ¬ v 115 := u9x0 (d17931 v h) (neg2 b74) b76 (neg2 b41) b118 b189 b17 (neg2 b3) b18
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : v 75 := u10x0 (d17932 v h) (neg2 b35) (neg2 b116) (neg2 b74) b76 (neg2 b41) b189 b17 (neg2 b3) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b27 : ¬ v 27 := u11x0 (d17940 v h) b153 (neg2 b35) (neg2 b74) b76 (neg2 b41) b118 b189 b17 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b46 : ¬ v 46 := u8x0 (d17941 v h) (neg2 b25) b27 b76 (neg2 b41) b6 b73 (neg2 b3)
  have b47 : ¬ v 47 := u9x0 (d17942 v h) (neg2 b25) b27 (neg2 b69) b76 (neg2 b41) b6 b73 (neg2 b3)
  have b43 : v 43 := u5x0 h.g18.c2273 b73 b46 b47 b76
  have b12 : v 12 := u23x0 (d17943 v h) (neg2 b43) b44 (neg2 b26) (neg2 b8) (neg2 b77) (neg2 b7) b78 b27 b153 (neg2 b21) (neg2 b35) (neg2 b84) b70 (neg2 b69) (neg2 b2) (neg2 b74) b76 b189 b6 b79 b73 (neg2 b3)
  have b11 : ¬ v 11 := u4x1 h.g0.c20 (neg2 b7) (neg2 b8) (neg2 b12)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b36 : ¬ v 36 := u4x2 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b38)
  have b37 : v 37 := u5x1 h.g17.c2060 b36 b78 b79 (neg2 b84)
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : ¬ v 88 := u5x4 h.g18.c2391 b44 b45 b78 b47
  exact u10x10 (d17756 v h) b88 b161 b156 b160 b6 (neg2 b74) b154 (neg2 b69) b17 b18

theorem d17945 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 35 ∨ ¬ v 116 ∨ v 112 ∨ ¬ v 106 ∨ ¬ v 69 ∨ ¬ v 2 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 41 ∨ v 118 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b43 : v 43 := u7x0 (d16839 v h) b75 b6 b76 (neg2 b69) (neg2 b41) b73
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b49 : ¬ v 49 := u8x0 (d17712 v h) (neg2 b43) (neg2 b12) b75 (neg2 b41) b76 b73 (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b27 : v 27 := u9x0 (d17927 v h) (neg2 b12) b75 b112 (neg2 b106) b76 b111 b73 (neg2 b3)
  have b57 : ¬ v 57 := u8x0 (d17709 v h) (neg2 b43) b75 (neg2 b41) b76 b6 b73 (neg2 b3)
  have b25 : ¬ v 25 := u4x0 h.g6.c534 (neg2 b27) (neg2 b41) (neg2 b43)
  have b153 : ¬ v 153 := u4x1 (d8010 v h) b57 b49 b17
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b161 : v 161 := u6x3 (d17171 v h) b6 (neg2 b69) (neg2 b163) b162 b160
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b37 : v 37 := u5x1 h.g16.c1898 b34 b70 b71 (neg2 b84)
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b45 : ¬ v 45 := u4x3 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b72 : v 72 := u5x4 h.g17.c2222 b42 b45 b70 b71
  exact u3x3 h.g23.c3252 (neg2 b121) (neg2 b72) b4

theorem d17946 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 76 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b115 : ¬ v 115 := u9x0 (d17931 v h) (neg2 b74) b76 (neg2 b41) b118 b189 b17 (neg2 b3) b18
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b35 : ¬ v 35 := u9x0 (d17944 v h) (neg2 b74) b76 (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b75 : v 75 := u16x0 (d17945 v h) b35 (neg2 b116) b112 (neg2 b106) (neg2 b69) (neg2 b2) (neg2 b74) b76 (neg2 b41) b118 b189 b6 b79 b17 (neg2 b3)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b19 : v 19 := u8x0 (d17719 v h) b162 b198 (neg2 b75) b6 (neg2 b74) (neg2 b69) b17
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b20 : ¬ v 20 := u6x4 (d17833 v h) (neg2 b19) (neg2 b5) b153 (neg2 b21) b189
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b165 : ¬ v 165 := u3x0 h.g26.c3535 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b85 : ¬ v 85 := u5x0 (d17371 v h) b44 b110 b111 b112
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b46 : ¬ v 46 := u8x0 (d17941 v h) (neg2 b25) b27 b76 (neg2 b41) b6 b73 (neg2 b3)
  have b47 : ¬ v 47 := u9x0 (d17942 v h) (neg2 b25) b27 (neg2 b69) b76 (neg2 b41) b6 b73 (neg2 b3)
  have b43 : v 43 := u5x0 h.g18.c2273 b73 b46 b47 b76
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b80 : v 80 := u5x4 h.g18.c2384 b44 b45 b78 b79
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b204 : ¬ v 204 := u6x5 (d15065 v h) b28 b201 b202 (neg2 b80) (neg2 b77)
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  exact u5x5 h.g38.c4826 b27 b35 b168 b204 b240

theorem d17947 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 13 ∨ ¬ v 11 ∨ ¬ v 46 ∨ ¬ v 69 ∨ v 25 ∨ v 115 ∨ ¬ v 70 ∨ ¬ v 14 ∨ ¬ v 41 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b80 : v 80 := u5x4 h.g11.c1228 b8 (neg2 b69) (neg2 b70) b79
  have b16 : v 16 := u5x4 h.g11.c1230 b8 (neg2 b69) (neg2 b70) b79
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b15 : ¬ v 15 := u4x1 h.g0.c28 (neg2 b13) (neg2 b14) (neg2 b16)
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b44 : v 44 := u5x0 h.g18.c2338 b77 b78 b47 b48
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  exact u4x4 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44) (neg2 b46)

theorem d17948 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 67 ∨ ¬ v 11 ∨ v 153 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b2 : ¬ v 2 := u9x7 (d17786 v h) (neg2 b26) b153 b67 (neg2 b35) (neg2 b11) b25 (neg2 b27) b189
  exact u5x5 h.g34.c4420 b2 b34 b153 b189 b225

theorem d17949 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 69 ∨ v 153 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 115 ∨ ¬ v 43 ∨ v 101 ∨ ¬ v 14 ∨ v 74 ∨ v 76 ∨ ¬ v 41 ∨ v 189 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x0 h.g6.c534 (neg2 b27) (neg2 b41) (neg2 b43)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b38 : ¬ v 38 := u4x1 h.g7.c632 (neg2 b35) (neg2 b43) (neg2 b46)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g1.c128 (neg2 b11) (neg2 b43) (neg2 b46)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b8 : v 8 := u12x0 (d17947 v h) (neg2 b13) (neg2 b11) (neg2 b46) (neg2 b69) b25 b115 (neg2 b70) (neg2 b14) (neg2 b41) b79 (neg2 b3)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b7 : ¬ v 7 := u4x0 h.g0.c21 (neg2 b13) (neg2 b8) (neg2 b14)
  have b26 : ¬ v 26 := u8x0 (d17948 v h) b67 (neg2 b11) b153 b25 (neg2 b27) (neg2 b35) b189
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  exact u4x4 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46) (neg2 b48)

theorem d17950 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 46 ∨ ¬ v 69 ∨ v 153 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 115 ∨ ¬ v 43 ∨ v 47 ∨ v 101 ∨ v 71 ∨ v 106 ∨ ¬ v 41 ∨ v 189 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x0 h.g6.c534 (neg2 b27) (neg2 b41) (neg2 b43)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : v 80 := u5x4 h.g11.c1228 b8 (neg2 b69) (neg2 b70) b79
  have b16 : v 16 := u5x4 h.g11.c1230 b8 (neg2 b69) (neg2 b70) b79
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b44 : v 44 := u5x0 h.g18.c2356 b77 b46 b47 b48
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b40 : v 40 := u5x4 h.g17.c2016 b36 b77 (neg2 b82) b79
  have b45 : v 45 := u5x1 h.g18.c2242 b42 b46 b71 b48
  have b5 : ¬ v 5 := u4x0 h.g1.c126 (neg2 b7) (neg2 b43) (neg2 b44)
  have b32 : ¬ v 32 := u4x1 h.g6.c522 (neg2 b27) (neg2 b35) (neg2 b40)
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  exact u5x5 h.g13.c1574 b25 b29 b66 b67 b32

theorem d17951 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 153 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 115 ∨ ¬ v 43 ∨ v 101 ∨ ¬ v 14 ∨ v 71 ∨ v 74 ∨ v 76 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x0 h.g6.c534 (neg2 b27) (neg2 b41) (neg2 b43)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b46 : ¬ v 46 := u15x0 (d17949 v h) (neg2 b69) b153 (neg2 b27) (neg2 b35) b115 (neg2 b43) b101 (neg2 b14) b74 b76 (neg2 b41) b189 b79 (neg2 b3)
  have b8 : v 8 := u16x0 (d17950 v h) b46 (neg2 b69) b153 (neg2 b27) (neg2 b35) b115 (neg2 b43) b47 b101 b71 b106 (neg2 b41) b189 b79 (neg2 b3)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b80 : v 80 := u5x4 h.g18.c2348 b44 b77 b46 b79
  have b48 : v 48 := u5x4 h.g18.c2350 b44 b77 b46 b79
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b40 : ¬ v 40 := u4x1 h.g7.c634 (neg2 b35) (neg2 b43) (neg2 b48)
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b36 : v 36 := u5x0 h.g16.c2007 b77 b78 b79 b40
  have b5 : ¬ v 5 := u4x0 h.g1.c130 (neg2 b15) (neg2 b43) (neg2 b48)
  have b39 : ¬ v 39 := u4x3 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b36)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b37 : v 37 := u5x1 h.g15.c1824 b33 b66 b39 b40
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d17952 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 69 ∨ v 153 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 43 ∨ v 101 ∨ v 71 ∨ v 106 ∨ v 189 ∨ v 111 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b30 : ¬ v 30 := u4x1 h.g6.c548 (neg2 b27) (neg2 b43) (neg2 b46)
  have b38 : ¬ v 38 := u4x1 h.g7.c632 (neg2 b35) (neg2 b43) (neg2 b46)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g1.c128 (neg2 b11) (neg2 b43) (neg2 b46)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b26 : ¬ v 26 := u8x0 (d17948 v h) b67 (neg2 b11) b153 b25 (neg2 b27) (neg2 b35) b189
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b80 : ¬ v 80 := u5x4 h.g14.c1618 b26 b69 b30 b71
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  exact u4x4 (d17368 v h) b77 b110 b111 b112

theorem d17953 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 46 ∨ v 77 ∨ ¬ v 70 ∨ ¬ v 41 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  exact u4x4 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41) (neg2 b44)

theorem d17954 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 35 ∨ v 101 ∨ v 74 ∨ v 76 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b43 : v 43 := u5x0 h.g18.c2255 b73 b74 b47 b76
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b57 : ¬ v 57 := u7x4 (d16729 v h) (neg2 b41) b74 (neg2 b14) b76 b73 (neg2 b3)
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u4x0 h.g6.c534 (neg2 b27) (neg2 b41) (neg2 b43)
  have b153 : ¬ v 153 := u10x6 (d17586 v h) b76 b57 b33 (neg2 b27) b74 b6 (neg2 b70) b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : ¬ v 69 := u16x0 (d17951 v h) b153 (neg2 b27) (neg2 b35) b115 (neg2 b43) b101 (neg2 b14) b71 b74 b76 (neg2 b41) b33 b189 b79 (neg2 b3)
  have b46 : ¬ v 46 := u12x0 (d17952 v h) b69 b153 b25 (neg2 b27) (neg2 b35) (neg2 b43) b101 b71 b106 b189 b111
  have b80 : v 80 := u7x0 (d17953 v h) b46 b77 (neg2 b70) (neg2 b41) b79 (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b72 : v 72 := u5x4 h.g17.c2186 b42 b69 b46 b71
  have b40 : ¬ v 40 := u4x1 h.g7.c634 (neg2 b35) (neg2 b43) (neg2 b48)
  have b8 : v 8 := u3x2 h.g22.c3186 (neg2 b112) (neg2 b72)
  have b15 : v 15 := u5x0 h.g44.c6127 b40 b153 b189 b225
  have b36 : v 36 := u5x0 h.g16.c2007 b77 b78 b79 b40
  have b5 : ¬ v 5 := u4x0 h.g1.c130 (neg2 b15) (neg2 b43) (neg2 b48)
  have b39 : ¬ v 39 := u4x3 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b36)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b37 : v 37 := u5x1 h.g15.c1824 b33 b66 b39 b40
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d17955 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 7 ∨ v 44 ∨ v 67 ∨ ¬ v 13 ∨ v 153 ∨ v 25 ∨ ¬ v 31 ∨ v 115 ∨ v 47 ∨ v 101 ∨ v 33 ∨ v 189 ∨ v 111 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : v 78 := u5x2 h.g18.c2336 b44 b77 b47 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b2 : ¬ v 2 := u4x0 h.g0.c68 (neg2 b13) (neg2 b26) (neg2 b31)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  exact u8x8 (d12581 v h) b68 (neg2 b34) (neg2 b26) (neg2 b78) b33 b67 b66 b25

theorem d17956 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 67 ∨ ¬ v 13 ∨ ¬ v 11 ∨ ¬ v 46 ∨ v 153 ∨ ¬ v 31 ∨ v 115 ∨ v 101 ∨ ¬ v 14 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b31)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b7 : ¬ v 7 := u4x0 h.g0.c21 (neg2 b13) (neg2 b8) (neg2 b14)
  have b80 : v 80 := u14x0 (d17955 v h) b7 b44 b67 (neg2 b13) b153 b25 (neg2 b31) b115 b47 b101 b33 b189 b111
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b48 : v 48 := u5x4 h.g18.c2338 b44 b77 b78 b47
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  exact u4x4 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46) (neg2 b48)

theorem d17957 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 153 ∨ ¬ v 31 ∨ v 27 ∨ ¬ v 35 ∨ v 115 ∨ v 160 ∨ v 124 ∨ v 196 ∨ ¬ v 43 ∨ ¬ v 14 ∨ v 71 ∨ v 74 ∨ v 76 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 79 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b31)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b38 : ¬ v 38 := u4x1 h.g7.c632 (neg2 b35) (neg2 b43) (neg2 b46)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g1.c128 (neg2 b11) (neg2 b43) (neg2 b46)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b8 : ¬ v 8 := u15x0 (d17956 v h) b67 (neg2 b13) (neg2 b11) (neg2 b46) b153 (neg2 b31) b115 b101 (neg2 b14) (neg2 b41) b33 b189 b79 (neg2 b3)
  have b80 : v 80 := u5x4 h.g11.c1210 b8 b77 b12 b79
  have b72 : ¬ v 72 := u5x4 h.g11.c1202 b8 b77 (neg2 b70) b79
  have b69 : ¬ v 69 := u12x4 (d17947 v h) b8 (neg2 b13) (neg2 b11) (neg2 b46) b25 b115 (neg2 b70) (neg2 b14) (neg2 b41) b79 (neg2 b3)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b19 : v 19 := u10x1 (d16293 v h) b5 b126 b162 b234 b198 b160 b196 b124 b106
  exact u4x4 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43) (neg2 b46)

theorem d17958 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 19 ∨ ¬ v 112 ∨ v 42 ∨ v 66 ∨ v 46 ∨ v 153 ∨ v 77 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 70 ∨ v 47 ∨ v 74 ∨ ¬ v 41 ∨ v 189 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b112 : v 112 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b72 : ¬ v 72 := u5x4 h.g11.c1202 b8 b77 (neg2 b70) b79
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b45 : v 45 := u5x1 h.g18.c2246 b42 b46 b47 b72
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b37 : ¬ v 37 := u4x1 h.g7.c631 (neg2 b35) (neg2 b43) (neg2 b45)
  have b21 : ¬ v 21 := u4x1 h.g5.c435 (neg2 b19) (neg2 b43) (neg2 b45)
  have b44 : v 44 := u5x0 h.g18.c2356 b77 b46 b47 b48
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b68 : v 68 := u5x2 (d16877 v h) b74 b21 b66 b17
  have b7 : ¬ v 7 := u4x0 h.g1.c131 (neg2 b9) (neg2 b44) (neg2 b45)
  exact u3x3 h.g22.c3185 (neg2 b112) (neg2 b68) b7

theorem d17959 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 42 ∨ v 78 ∨ v 66 ∨ v 46 ∨ v 153 ∨ v 77 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 70 ∨ v 47 ∨ v 74 ∨ ¬ v 41 ∨ v 189 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b8 : v 8 := u18x0 (d17958 v h) (neg2 b19) (neg2 b112) b42 b66 b46 b153 b77 (neg2 b35) (neg2 b43) (neg2 b70) b47 b74 (neg2 b41) b189 b79 b17 (neg2 b3)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b48 : v 48 := u5x4 h.g18.c2350 b44 b77 b46 b79
  have b40 : ¬ v 40 := u4x1 h.g7.c634 (neg2 b35) (neg2 b43) (neg2 b48)
  have b24 : ¬ v 24 := u4x1 h.g5.c438 (neg2 b19) (neg2 b43) (neg2 b48)
  have b36 : v 36 := u5x0 h.g16.c2007 b77 b78 b79 b40
  have b20 : v 20 := u5x0 h.g13.c1438 b77 b78 b79 b24
  exact u4x4 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35) (neg2 b36)

theorem d17960 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 35 ∨ v 76 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u8x0 (d17946 v h) b76 (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b27 : ¬ v 27 := u12x0 (d17954 v h) (neg2 b35) b101 b74 b76 (neg2 b41) b33 b189 b6 b79 b17 (neg2 b3)
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b25 : ¬ v 25 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b31)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b43 : v 43 := u5x0 h.g18.c2255 b73 b74 b47 b76
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b46 : ¬ v 46 := u20x0 (d17957 v h) b153 (neg2 b31) b27 (neg2 b35) b115 b160 b124 b196 (neg2 b43) (neg2 b14) b71 b74 b76 (neg2 b41) b33 b189 b79 (neg2 b3) b18
  have b80 : v 80 := u7x0 (d17953 v h) b46 b77 (neg2 b70) (neg2 b41) b79 (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b19 : ¬ v 19 := u17x0 (d17959 v h) b42 b78 b66 b46 b153 b77 (neg2 b35) (neg2 b43) (neg2 b70) b47 b74 (neg2 b41) b189 b79 b17 (neg2 b3)
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b69 : ¬ v 69 := u11x8 (d15700 v h) (neg2 b75) b124 b196 b160 b126 b162 b234 b198 b19 b6
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b40 : ¬ v 40 := u4x1 h.g7.c634 (neg2 b35) (neg2 b43) (neg2 b48)
  have b15 : ¬ v 15 := u4x1 h.g1.c130 (neg2 b5) (neg2 b43) (neg2 b48)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d17961 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 76 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u8x0 (d17946 v h) b76 (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b57 : ¬ v 57 := u7x4 (d16729 v h) (neg2 b41) b74 (neg2 b14) b76 b73 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b27 : ¬ v 27 := u12x0 (d17954 v h) (neg2 b35) b101 b74 b76 (neg2 b41) b33 b189 b6 b79 b17 (neg2 b3)
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b25 : ¬ v 25 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b31)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b153 : v 153 := u9x0 (d17960 v h) (neg2 b35) b76 (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b49 : v 49 := u4x2 (d8010 v h) b57 (neg2 b153) b17
  have b80 : ¬ v 80 := u6x0 (d17566 v h) b151 b115 b25 b33 (neg2 b153)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b46 : ¬ v 46 := u8x2 (d17937 v h) (neg2 b49) (neg2 b8) b80 b77 (neg2 b41) b79 (neg2 b3)
  exact u7x7 (d17953 v h) b80 b46 b77 (neg2 b70) (neg2 b41) b79 (neg2 b3)

theorem d17962 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 46 ∨ ¬ v 5 ∨ v 77 ∨ ¬ v 27 ∨ v 57 ∨ v 101 ∨ ¬ v 41 ∨ v 6 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b49 : ¬ v 49 := u8x0 (d17937 v h) (neg2 b8) (neg2 b46) b80 b77 (neg2 b41) b79 (neg2 b3)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  exact u2x2 (d8047 v h) (neg2 b122) b2

theorem d17963 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 78 ∨ ¬ v 38 ∨ ¬ v 46 ∨ v 77 ∨ ¬ v 39 ∨ ¬ v 14 ∨ ¬ v 41 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b40 : ¬ v 40 := u4x3 h.g3.c280 (neg2 b14) (neg2 b16) (neg2 b39)
  have b44 : v 44 := u5x0 h.g18.c2332 b77 b78 b79 b48
  have b36 : v 36 := u5x0 h.g16.c2007 b77 b78 b79 b40
  exact u4x4 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b44) (neg2 b46)

theorem d17964 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 5 ∨ v 153 ∨ ¬ v 27 ∨ ¬ v 39 ∨ v 115 ∨ ¬ v 43 ∨ v 57 ∨ v 101 ∨ ¬ v 14 ∨ ¬ v 41 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x0 h.g6.c534 (neg2 b27) (neg2 b41) (neg2 b43)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b80 : v 80 := u12x0 (d17962 v h) (neg2 b46) (neg2 b5) b77 (neg2 b27) b57 b101 (neg2 b41) b6 b79 b17 (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b16 : ¬ v 16 := u10x0 (d17963 v h) b78 (neg2 b38) (neg2 b46) b77 (neg2 b39) (neg2 b14) (neg2 b41) b79 (neg2 b3)
  have b8 : v 8 := u5x0 h.g11.c1203 b77 (neg2 b70) b79 b16
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b36 : ¬ v 36 := u4x2 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b39)
  have b48 : v 48 := u5x4 h.g18.c2338 b44 b77 b78 b47
  have b40 : v 40 := u5x4 h.g17.c2016 b36 b77 (neg2 b82) b79
  exact u4x4 h.g7.c643 (neg2 b38) (neg2 b40) (neg2 b46) (neg2 b48)

theorem d17965 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 34 ∨ v 78 ∨ v 46 ∨ ¬ v 5 ∨ v 77 ∨ v 153 ∨ ¬ v 39 ∨ ¬ v 43 ∨ ¬ v 70 ∨ ¬ v 14 ∨ ¬ v 41 ∨ v 189 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b72 : ¬ v 72 := u5x4 h.g11.c1202 b8 b77 (neg2 b70) b79
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  have b40 : ¬ v 40 := u4x3 h.g3.c280 (neg2 b14) (neg2 b16) (neg2 b39)
  have b44 : v 44 := u5x0 h.g18.c2356 b77 b46 b47 b48
  have b36 : v 36 := u5x0 h.g16.c2007 b77 b78 b79 b40
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b45 : v 45 := u5x1 h.g18.c2246 b42 b46 b47 b72
  have b37 : ¬ v 37 := u4x1 h.g7.c635 (neg2 b36) (neg2 b44) (neg2 b45)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d17966 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 76 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b74 : ¬ v 74 := u8x0 (d17946 v h) b76 (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b35 : ¬ v 35 := u8x0 (d17961 v h) b76 (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b57 : ¬ v 57 := u7x4 (d16729 v h) (neg2 b41) b74 (neg2 b14) b76 b73 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b43 : v 43 := u5x0 h.g18.c2255 b73 b74 b47 b76
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b25 : ¬ v 25 := u4x0 h.g6.c534 (neg2 b27) (neg2 b41) (neg2 b43)
  have b153 : ¬ v 153 := u10x6 (d17586 v h) b76 b57 b33 (neg2 b27) b74 b6 (neg2 b70) b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b46 : ¬ v 46 := u16x0 (d17964 v h) (neg2 b5) b153 (neg2 b27) (neg2 b39) b115 (neg2 b43) b57 b101 (neg2 b14) (neg2 b41) b189 b6 b79 b17 (neg2 b3)
  have b80 : v 80 := u7x0 (d17953 v h) b46 b77 (neg2 b70) (neg2 b41) b79 (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b8 : v 8 := u15x0 (d17965 v h) (neg2 b34) b78 b46 (neg2 b5) b77 b153 (neg2 b39) (neg2 b43) (neg2 b70) (neg2 b14) (neg2 b41) b189 b79 (neg2 b3)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b36 : ¬ v 36 := u4x2 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b39)
  have b48 : v 48 := u5x4 h.g18.c2350 b44 b77 b46 b79
  have b84 : ¬ v 84 := u5x4 h.g16.c2015 b36 b77 (neg2 b82) b79
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b15 : ¬ v 15 := u4x1 h.g1.c130 (neg2 b5) (neg2 b43) (neg2 b48)
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u6x0 (d16722 v h) (neg2 b34) b153 b189 (neg2 b27) (neg2 b29)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b10 : ¬ v 10 := u4x0 h.g3.c276 (neg2 b14) (neg2 b37) (neg2 b39)
  have b230 : ¬ v 230 := u5x2 (d16901 v h) b94 b226 b228 b229
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b194 : v 194 := u5x3 h.g40.c5197 b10 b122 b45 b230
  exact u3x3 h.g45.c6481 (neg2 b267) (neg2 b194) b18

theorem d17967 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 38 ∨ ¬ v 46 ∨ v 25 ∨ ¬ v 39 ∨ v 115 ∨ ¬ v 70 ∨ ¬ v 14 ∨ ¬ v 41 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : v 80 := u5x4 h.g11.c1210 b8 b77 b12 b79
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b78 : v 78 := u10x1 (d17963 v h) (neg2 b16) (neg2 b38) (neg2 b46) b77 (neg2 b39) (neg2 b14) (neg2 b41) b79 (neg2 b3)
  exact u4x4 (d17111 v h) b116 b115 b25 (neg2 b78)

theorem d17968 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 8 ∨ ¬ v 46 ∨ ¬ v 31 ∨ v 83 ∨ ¬ v 39 ∨ v 35 ∨ v 228 ∨ v 192 ∨ v 57 ∨ v 101 ∨ ¬ v 14 ∨ ¬ v 41 ∨ v 81 ∨ v 6 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b36 : ¬ v 36 := u4x2 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b39)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b25 : ¬ v 25 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b31)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b49 : ¬ v 49 := u8x0 (d17937 v h) (neg2 b8) (neg2 b46) b80 b77 (neg2 b41) b79 (neg2 b3)
  have b78 : v 78 := u5x2 h.g18.c2336 b44 b77 b47 b80
  have b82 : ¬ v 82 := u5x2 h.g16.c2014 b36 b77 b79 b80
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b34 : ¬ v 34 := u4x2 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b39)
  have b4 : ¬ v 4 := u4x0 h.g2.c236 (neg2 b14) (neg2 b26) (neg2 b31)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g37.c4754 b6 b35 (neg2 b163) b194 b230

theorem d17969 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 153 ∨ ¬ v 31 ∨ v 83 ∨ ¬ v 39 ∨ v 35 ∨ v 228 ∨ v 192 ∨ v 115 ∨ ¬ v 43 ∨ v 57 ∨ v 101 ∨ ¬ v 14 ∨ ¬ v 41 ∨ v 81 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b25 : ¬ v 25 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b31)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b8 : v 8 := u11x0 (d17967 v h) (neg2 b38) (neg2 b46) b25 (neg2 b39) b115 (neg2 b70) (neg2 b14) (neg2 b41) b79 (neg2 b3)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b36 : ¬ v 36 := u4x2 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b39)
  have b80 : v 80 := u18x0 (d17968 v h) (neg2 b8) (neg2 b46) (neg2 b31) b83 (neg2 b39) b35 b228 b192 b57 b101 (neg2 b14) (neg2 b41) b81 b6 b79 b17 (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b40 : v 40 := u5x4 h.g17.c2016 b36 b77 (neg2 b82) b79
  have b48 : v 48 := u5x4 h.g18.c2338 b44 b77 b78 b47
  exact u4x4 h.g7.c643 (neg2 b38) (neg2 b40) (neg2 b46) (neg2 b48)

theorem d17970 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 31 ∨ v 27 ∨ v 83 ∨ ¬ v 39 ∨ v 35 ∨ v 228 ∨ v 192 ∨ v 115 ∨ ¬ v 43 ∨ v 57 ∨ v 101 ∨ ¬ v 14 ∨ v 71 ∨ ¬ v 41 ∨ v 81 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b31)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b46 : ¬ v 46 := u20x0 (d17969 v h) b153 (neg2 b31) b83 (neg2 b39) b35 b228 b192 b115 (neg2 b43) b57 b101 (neg2 b14) (neg2 b41) b81 b189 b6 b79 b17 (neg2 b3)
  have b80 : v 80 := u7x0 (d17953 v h) b46 b77 (neg2 b70) (neg2 b41) b79 (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b8 : v 8 := u15x0 (d17965 v h) (neg2 b34) b78 b46 (neg2 b5) b77 b153 (neg2 b39) (neg2 b43) (neg2 b70) (neg2 b14) (neg2 b41) b189 b79 (neg2 b3)
  have b26 : ¬ v 26 := u4x0 h.g6.c516 (neg2 b31) (neg2 b34) (neg2 b39)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b36 : ¬ v 36 := u4x2 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b39)
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b154 : v 154 := u9x8 (d15426 v h) b18 b4 (neg2 b80) b101 b118 b111 b26 b27
  have b48 : v 48 := u5x4 h.g18.c2350 b44 b77 b46 b79
  have b40 : v 40 := u5x4 h.g17.c2016 b36 b77 (neg2 b82) b79
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b69 : ¬ v 69 := u3x1 h.g25.c3460 (neg2 b154) b4
  have b42 : ¬ v 42 := u4x2 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b48)
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b12 : ¬ v 12 := u4x0 h.g3.c250 (neg2 b14) (neg2 b30) (neg2 b31)
  have b38 : ¬ v 38 := u4x2 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b39)
  exact u5x5 h.g42.c5576 b12 b38 b46 b194 b230

theorem d17971 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u8x0 (d17946 v h) b76 (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b57 : ¬ v 57 := u7x4 (d16729 v h) (neg2 b41) b74 (neg2 b14) b76 b73 (neg2 b3)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b43 : v 43 := u5x0 h.g18.c2255 b73 b74 b47 b76
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b35 : ¬ v 35 := u8x0 (d17961 v h) b76 (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b83 : ¬ v 83 := u5x3 h.g16.c1927 b35 b73 b74 b76
  have b27 : ¬ v 27 := u8x0 (d17966 v h) b76 (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b25 : ¬ v 25 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b31)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b153 : v 153 := u20x0 (d17970 v h) (neg2 b31) b27 b83 (neg2 b39) b35 b228 b192 b115 (neg2 b43) b57 b101 (neg2 b14) b71 (neg2 b41) b81 b189 b17 (neg2 b3) b18
  have b49 : v 49 := u4x2 (d8010 v h) b57 (neg2 b153) b17
  have b80 : ¬ v 80 := u6x0 (d17566 v h) b151 b115 b25 b33 (neg2 b153)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b46 : ¬ v 46 := u8x2 (d17937 v h) (neg2 b49) (neg2 b8) b80 b77 (neg2 b41) b79 (neg2 b3)
  exact u7x7 (d17953 v h) b80 b46 b77 (neg2 b70) (neg2 b41) b79 (neg2 b3)

theorem d17972 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 153 ∨ v 70 ∨ v 154 ∨ ¬ v 69 ∨ ¬ v 76 ∨ ¬ v 41 ∨ v 118 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  exact u15x15 (d17739 v h) (neg2 b27) (neg2 b41) b153 b190 b226 (neg2 b25) (neg2 b26) (neg2 b76) b118 b6 b189 b154 b70 b17 b18

theorem d17973 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 16 ∨ ¬ v 46 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 41 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g4.c343 (neg2 b3) (neg2 b16) (neg2 b57)
  exact u5x5 h.g21.c2919 b59 b73 b62 b75 b64

theorem d17974 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 14 ∨ ¬ v 80 ∨ v 93 ∨ ¬ v 78 ∨ v 178 ∨ ¬ v 69 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b180 : ¬ v 180 := u5x2 (d17204 v h) (neg2 b69) b14 b178 b179
  have b216 : ¬ v 216 := u5x2 (d17260 v h) (neg2 b69) b14 b214 b215
  have b252 : ¬ v 252 := u4x1 (d17304 v h) b93 b251 b250
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d17975 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 248 ∨ ¬ v 80 ∨ v 369 ∨ v 256 ∨ v 30 ∨ v 26 ∨ ¬ v 74 ∨ v 309 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b311 : ¬ v 311 := u3x0 h.g49.c6845 (neg2 b194) b18
  have b371 : ¬ v 371 := u3x0 h.g54.c7342 (neg2 b194) b26
  have b310 : v 310 := u5x1 (d16971 v h) b248 (neg2 b74) b311 b309
  have b370 : v 370 := u5x4 (d17076 v h) b256 b371 b369 (neg2 b80)
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  exact u3x3 h.g54.c7338 (neg2 b370) (neg2 b176) b30

theorem d17976 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 194 ∨ ¬ v 80 ∨ v 230 ∨ v 93 ∨ ¬ v 78 ∨ v 178 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 69 ∨ ¬ v 41 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b31 : v 31 := u8x0 (d17974 v h) b14 (neg2 b80) b93 (neg2 b78) b178 (neg2 b69) b81
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b39 : ¬ v 39 := u4x3 h.g6.c521 (neg2 b27) (neg2 b31) (neg2 b35)
  exact u5x5 h.g43.c5901 b14 b39 b47 b194 b230

theorem d17977 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 369 ∨ v 256 ∨ v 230 ∨ v 246 ∨ v 93 ∨ v 72 ∨ v 30 ∨ ¬ v 78 ∨ v 26 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 74 ∨ ¬ v 41 ∨ v 81 ∨ v 309 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inl z))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b194 : ¬ v 194 := u10x0 (d17975 v h) b248 (neg2 b80) b369 b256 b30 b26 (neg2 b74) b309 b18
  have b14 : v 14 := u13x0 (d17976 v h) b194 (neg2 b80) b230 b93 (neg2 b78) b178 (neg2 b25) (neg2 b27) (neg2 b35) (neg2 b69) (neg2 b41) b81
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b29 : v 29 := u5x1 h.g14.c1677 b26 b30 b31 b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  exact u5x5 h.g40.c5251 b10 b37 b45 b194 b230

theorem d17978 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 26 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 74 ∨ ¬ v 76 ∨ ¬ v 41 ∨ v 81 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b72 : ¬ v 72 := u5x4 h.g11.c1157 b6 (neg2 b69) b12 b75
  have b16 : v 16 := u5x4 h.g11.c1158 b6 (neg2 b69) b12 b75
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b57 : ¬ v 57 := u9x0 (d17973 v h) (neg2 b16) (neg2 b46) (neg2 b25) (neg2 b27) b75 (neg2 b41) b73 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b122 : v 122 := u8x0 (d17689 v h) b43 b230 b57 (neg2 b27) (neg2 b25) b6 b17
  have b369 : ¬ v 369 := u3x0 h.g54.c7326 (neg2 b122) b26
  have b80 : ¬ v 80 := u19x0 (d17977 v h) b369 b256 b230 b246 b93 b72 b30 (neg2 b78) b26 (neg2 b25) (neg2 b27) (neg2 b35) (neg2 b74) (neg2 b41) b81 b309 (neg2 b3) b18
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b24 : ¬ v 24 := u4x3 h.g2.c218 (neg2 b8) (neg2 b16) (neg2 b20)
  have b49 : ¬ v 49 := u8x0 (d17937 v h) (neg2 b8) (neg2 b46) b80 b77 (neg2 b41) b79 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b220 : ¬ v 220 := u4x1 (d17264 v h) b89 b218 b219
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b367 : ¬ v 367 := u2x0 h.g54.c7307 b220
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b366 : v 366 := u5x4 (d17069 v h) b256 b367 b365 (neg2 b76)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  exact u2x2 h.g54.c7299 (neg2 b366) b184

theorem d17979 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 44 ∨ v 80 ∨ ¬ v 12 ∨ v 77 ∨ ¬ v 41 ∨ v 79 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g8.c731 (neg2 b41) (neg2 b44) (neg2 b57)
  exact u5x5 h.g21.c2998 b60 b77 b62 b79 b80

theorem d17981 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 256 ∨ v 24 ∨ ¬ v 76 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b267 : ¬ v 267 := u3x0 h.g45.c6481 (neg2 b194) b18
  have b367 : ¬ v 367 := u3x0 h.g54.c7309 (neg2 b194) b18
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b366 : v 366 := u5x4 (d17069 v h) b256 b367 b365 (neg2 b76)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  exact u2x2 h.g54.c7299 (neg2 b366) b184

theorem d17983 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 194 ∨ v 230 ∨ v 45 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  exact u5x5 h.g40.c5251 b10 b37 b45 b194 b230

theorem d17984 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 26 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 74 ∨ ¬ v 76 ∨ ¬ v 41 ∨ v 81 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b46 : ¬ v 46 := u12x0 (d17978 v h) b26 (neg2 b25) (neg2 b27) (neg2 b35) (neg2 b74) (neg2 b76) (neg2 b41) b81 b17 (neg2 b3) b18
  have b48 : v 48 := u5x4 h.g18.c2269 b43 b73 b46 b75
  have b32 : ¬ v 32 := u4x1 h.g6.c539 (neg2 b25) (neg2 b41) (neg2 b48)
  have b146 : ¬ v 146 := u3x0 h.g25.c3412 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b12 : v 12 := u5x2 h.g11.c1158 b6 (neg2 b69) b75 b16
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b24 : ¬ v 24 := u4x1 h.g5.c442 (neg2 b20) (neg2 b44) (neg2 b48)
  have b45 : ¬ v 45 := u4x3 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b44)
  have b57 : ¬ v 57 := u8x0 (d17979 v h) (neg2 b44) b80 (neg2 b12) b77 (neg2 b41) b79 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b194 : ¬ v 194 := u6x0 (d17981 v h) b256 b24 (neg2 b76) b17 b18
  have b29 : ¬ v 29 := u8x0 (d17983 v h) b194 b230 b45 (neg2 b25) (neg2 b27) (neg2 b35) (neg2 b3)
  have b71 : v 71 := u5x3 h.g14.c1664 b26 b29 (neg2 b78) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3650 (neg2 b71) b16
  have b147 : ¬ v 147 := u3x0 h.g25.c3418 (neg2 b71) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3882 (neg2 b71) b16
  have b148 : v 148 := u8x1 (d17392 v h) (neg2 b69) b256 b182 b218 b219 b183 b16
  exact u4x4 (d17152 v h) b81 (neg2 b148) b147 b146

theorem d17985 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 12 ∨ ¬ v 48 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 41 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g8.c735 (neg2 b41) (neg2 b48) (neg2 b57)
  exact u5x5 h.g21.c2919 b59 b73 b62 b75 b64

theorem d17986 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 153 ∨ ¬ v 74 ∨ ¬ v 76 ∨ ¬ v 41 ∨ v 81 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b26 : ¬ v 26 := u14x0 (d17972 v h) (neg2 b25) (neg2 b27) b153 b70 b154 (neg2 b69) (neg2 b76) (neg2 b41) b118 b189 b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b46 : ¬ v 46 := u12x0 (d17978 v h) b26 (neg2 b25) (neg2 b27) (neg2 b35) (neg2 b74) (neg2 b76) (neg2 b41) b81 b17 (neg2 b3) b18
  have b48 : v 48 := u5x4 h.g18.c2269 b43 b73 b46 b75
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g6.c539 (neg2 b25) (neg2 b41) (neg2 b48)
  have b12 : v 12 := u5x2 h.g11.c1158 b6 (neg2 b69) b75 b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b80 : v 80 := u12x0 (d17984 v h) b26 (neg2 b25) (neg2 b27) (neg2 b35) (neg2 b74) (neg2 b76) (neg2 b41) b81 b17 (neg2 b3) b18
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b57 : ¬ v 57 := u9x0 (d17985 v h) (neg2 b12) (neg2 b48) (neg2 b25) (neg2 b27) b75 (neg2 b41) b73 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b122 : v 122 := u8x0 (d17689 v h) b43 b230 b57 (neg2 b27) (neg2 b25) b6 b17
  have b369 : ¬ v 369 := u3x0 h.g54.c7326 (neg2 b122) b26
  have b194 : ¬ v 194 := u10x0 (d17975 v h) b248 (neg2 b80) b369 b256 b30 b26 (neg2 b74) b309 b18
  have b14 : v 14 := u13x0 (d17976 v h) b194 (neg2 b80) b230 b93 (neg2 b78) b178 (neg2 b25) (neg2 b27) (neg2 b35) (neg2 b69) (neg2 b41) b81
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b29 : v 29 := u5x1 h.g14.c1678 b26 b30 b31 (neg2 b80)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  exact u8x8 (d17983 v h) (neg2 b29) b194 b230 b45 (neg2 b25) (neg2 b27) (neg2 b35) (neg2 b3)

theorem d17987 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 46 ∨ v 77 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 76 ∨ ¬ v 41 ∨ v 6 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b16 : v 16 := u5x4 h.g11.c1158 b6 (neg2 b69) b12 b75
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b8 : v 8 := u5x0 h.g11.c1237 (neg2 b69) b12 b79 b80
  have b24 : ¬ v 24 := u4x3 h.g2.c218 (neg2 b8) (neg2 b16) (neg2 b20)
  have b49 : ¬ v 49 := u8x0 (d17937 v h) (neg2 b8) (neg2 b46) b80 b77 (neg2 b41) b79 (neg2 b3)
  have b57 : ¬ v 57 := u8x0 (d17938 v h) (neg2 b8) (neg2 b46) b80 b77 (neg2 b41) b79 (neg2 b3)
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b220 : ¬ v 220 := u4x1 (d17264 v h) b89 b218 b219
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b367 : ¬ v 367 := u2x0 h.g54.c7307 b220
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b366 : v 366 := u5x4 (d17069 v h) b256 b367 b365 (neg2 b76)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  exact u2x2 h.g54.c7299 (neg2 b366) b184

theorem d17988 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 74 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b76 : v 76 := u7x0 (d17971 v h) (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b25 : ¬ v 25 := u12x0 (d17986 v h) (neg2 b27) (neg2 b35) b153 (neg2 b74) (neg2 b76) (neg2 b41) b81 b189 b17 (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b5 : ¬ v 5 := u8x3 (d17795 v h) b153 b67 (neg2 b35) (neg2 b78) b25 (neg2 b27) b189
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b72 : ¬ v 72 := u5x4 h.g11.c1157 b6 (neg2 b69) b12 b75
  have b80 : v 80 := u11x0 (d17987 v h) (neg2 b46) b77 (neg2 b69) (neg2 b74) (neg2 b76) (neg2 b41) b6 b79 b17 (neg2 b3)
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b34 : v 34 := u5x0 h.g16.c1900 b37 b70 (neg2 b83) b72
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b246 : ¬ v 246 := u3x0 h.g32.c4059 (neg2 b83) b38
  have b210 : ¬ v 210 := u3x0 h.g29.c3827 (neg2 b83) b38
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b212 : ¬ v 212 := u5x2 (d17251 v h) b12 (neg2 b69) b211 b210
  have b248 : ¬ v 248 := u5x2 (d17298 v h) b12 (neg2 b69) b246 b247
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  exact u5x5 (d16971 v h) b248 b310 (neg2 b74) b311 b309

theorem d17989 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 25 ∨ v 67 ∨ v 153 ∨ ¬ v 35 ∨ v 189 ∨ ¬ v 27 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b11 : ¬ v 11 := u9x4 (d17786 v h) (neg2 b26) b153 b67 (neg2 b35) b25 (neg2 b27) (neg2 b2) b189
  have b30 : v 30 := u9x1 (d17784 v h) b153 (neg2 b26) b67 (neg2 b35) b25 (neg2 b27) (neg2 b2) b189
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d17990 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 194 ∨ v 230 ∨ ¬ v 12 ∨ v 45 ∨ v 66 ∨ v 5 ∨ v 153 ∨ v 67 ∨ v 75 ∨ v 33 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b10 : v 10 := u5x0 h.g40.c5251 b37 b45 b194 b230
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d17991 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 230 ∨ v 255 ∨ v 93 ∨ ¬ v 12 ∨ ¬ v 44 ∨ ¬ v 78 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b45 : ¬ v 45 := u4x3 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b44)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b5 : ¬ v 5 := u8x3 (d17795 v h) b153 b67 (neg2 b35) (neg2 b78) b25 (neg2 b27) b189
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b24 : ¬ v 24 := u4x1 h.g5.c442 (neg2 b20) (neg2 b44) (neg2 b48)
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b194 : ¬ v 194 := u6x0 (d17981 v h) b256 b24 (neg2 b76) b17 b18
  have b37 : v 37 := u12x0 (d17990 v h) b194 b230 (neg2 b12) b45 b66 b5 b153 b67 b75 b33 b189
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b40 : ¬ v 40 := u4x3 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35)
  have b15 : ¬ v 15 := u4x1 h.g1.c134 (neg2 b7) (neg2 b44) (neg2 b48)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d17992 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 74 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b46 : ¬ v 46 := u10x0 (d17988 v h) (neg2 b27) (neg2 b35) (neg2 b74) (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b76 : v 76 := u7x0 (d17971 v h) (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b25 : ¬ v 25 := u12x0 (d17986 v h) (neg2 b27) (neg2 b35) b153 (neg2 b74) (neg2 b76) (neg2 b41) b81 b189 b17 (neg2 b3) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b5 : ¬ v 5 := u8x3 (d17795 v h) b153 b67 (neg2 b35) (neg2 b78) b25 (neg2 b27) b189
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b41) (neg2 b44)
  have b45 : ¬ v 45 := u4x3 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b44)
  have b12 : v 12 := u5x2 h.g11.c1210 b8 b77 b79 b80
  have b57 : ¬ v 57 := u8x0 (d17979 v h) (neg2 b44) b80 (neg2 b12) b77 (neg2 b41) b79 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b48 : ¬ v 48 := u17x0 (d17991 v h) b230 b255 b93 (neg2 b12) (neg2 b44) (neg2 b78) (neg2 b20) b25 (neg2 b27) (neg2 b35) (neg2 b74) (neg2 b76) b33 b189 b17 b18
  have b43 : v 43 := u5x0 h.g18.c2269 b73 b46 b75 b48
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b71 : v 71 := u5x3 h.g18.c2242 b42 b45 b46 b48
  have b199 : v 199 := u5x3 h.g35.c4465 b18 b127 b42 b235
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  exact u6x6 (d17227 v h) b6 (neg2 b69) b196 (neg2 b199) b198 b197

theorem d17993 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 12 ∨ ¬ v 48 ∨ ¬ v 36 ∨ v 77 ∨ ¬ v 35 ∨ v 75 ∨ ¬ v 41 ∨ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g8.c735 (neg2 b41) (neg2 b48) (neg2 b57)
  have b59 : v 59 := u5x0 h.g21.c2919 b73 b62 b75 b64
  have b60 : v 60 := u5x0 h.g21.c3000 b77 b62 b79 b64
  exact u4x4 h.g8.c686 (neg2 b35) (neg2 b36) (neg2 b59) (neg2 b60)

theorem d17994 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 24 ∨ v 254 ∨ ¬ v 36 ∨ ¬ v 11 ∨ v 234 ∨ ¬ v 9 ∨ v 37 ∨ v 46 ∨ v 127 ∨ v 77 ∨ ¬ v 35 ∨ ¬ v 74 ∨ ¬ v 76 ∨ ¬ v 41 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b12 : v 12 := u5x2 h.g11.c1158 b6 (neg2 b69) b75 b16
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b57 : ¬ v 57 := u11x0 (d17993 v h) (neg2 b12) (neg2 b48) (neg2 b36) b77 (neg2 b35) b75 (neg2 b41) b79 b73 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b54 : v 54 := u5x3 h.g42.c5609 b22 b127 b46 b235
  have b194 : ¬ v 194 := u6x0 (d17981 v h) b256 b24 (neg2 b76) b17 b18
  have b50 : ¬ v 50 := u4x2 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b54)
  have b158 : v 158 := u5x2 h.g40.c5233 b10 b37 b194 b230
  exact u5x5 h.g35.c4462 b18 b127 (neg2 b158) b50 b235

theorem d17995 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 74 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : v 76 := u7x0 (d17971 v h) (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u12x0 (d17986 v h) (neg2 b27) (neg2 b35) b153 (neg2 b74) (neg2 b76) (neg2 b41) b81 b189 b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b5 : ¬ v 5 := u8x3 (d17795 v h) b153 b67 (neg2 b35) (neg2 b78) b25 (neg2 b27) b189
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b46 : ¬ v 46 := u10x0 (d17988 v h) (neg2 b27) (neg2 b35) (neg2 b74) (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b80 : v 80 := u10x0 (d17992 v h) (neg2 b27) (neg2 b35) (neg2 b74) (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b32 : ¬ v 32 := u4x1 h.g6.c522 (neg2 b27) (neg2 b35) (neg2 b40)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b24 : ¬ v 24 := u4x1 h.g5.c414 (neg2 b20) (neg2 b36) (neg2 b40)
  have b48 : ¬ v 48 := u18x0 (d17994 v h) b24 b254 (neg2 b36) (neg2 b11) b234 (neg2 b9) b37 b46 b127 b77 (neg2 b35) (neg2 b74) (neg2 b76) (neg2 b41) b17 (neg2 b3) b18
  have b43 : v 43 := u5x0 h.g18.c2269 b73 b46 b75 b48
  have b44 : v 44 := u5x0 h.g18.c2350 b77 b46 b79 b48
  exact u4x4 h.g7.c630 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d17996 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 25 ∨ v 27 ∨ ¬ v 69 ∨ v 75 ∨ ¬ v 41 ∨ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b16 : v 16 := u5x4 h.g11.c1158 b6 (neg2 b69) b12 b75
  have b32 : v 32 := u5x4 h.g14.c1700 b27 b73 b30 b75
  exact u4x4 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25) (neg2 b32)

theorem d17997 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 25 ∨ v 27 ∨ ¬ v 69 ∨ v 75 ∨ ¬ v 41 ∨ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g6.c539 (neg2 b25) (neg2 b41) (neg2 b48)
  have b12 : v 12 := u5x2 h.g11.c1158 b6 (neg2 b69) b75 b16
  have b30 : v 30 := u5x2 h.g14.c1700 b27 b73 b75 b32
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d17998 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 74 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : v 76 := u7x0 (d17971 v h) (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u9x0 (d17995 v h) (neg2 b35) (neg2 b74) (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b46 : ¬ v 46 := u9x0 (d17996 v h) (neg2 b25) b27 (neg2 b69) b75 (neg2 b41) b6 b73 (neg2 b3)
  have b48 : ¬ v 48 := u9x0 (d17997 v h) (neg2 b25) b27 (neg2 b69) b75 (neg2 b41) b6 b73 (neg2 b3)
  have b43 : v 43 := u5x0 h.g18.c2269 b73 b46 b75 b48
  have b45 : v 45 := u5x1 h.g18.c2386 b44 b78 b79 b48
  have b37 : ¬ v 37 := u4x1 h.g7.c631 (neg2 b35) (neg2 b43) (neg2 b45)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g1.c127 (neg2 b9) (neg2 b43) (neg2 b45)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b16 : v 16 := u5x4 h.g11.c1158 b6 (neg2 b69) b12 b75
  have b32 : v 32 := u5x4 h.g14.c1700 b27 b73 b30 b75
  exact u4x4 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25) (neg2 b32)

theorem d17999 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 161 ∨ v 197 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 6 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b163 : ¬ v 163 := u6x2 (d17171 v h) b6 (neg2 b69) b161 b162 b160
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d17360 v h) b17 b266 b267

theorem d18000 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : v 76 := u7x0 (d17971 v h) (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b35 : ¬ v 35 := u8x0 (d17998 v h) (neg2 b74) (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b19 : v 19 := u8x0 (d17999 v h) b161 b197 (neg2 b69) (neg2 b74) (neg2 b76) b6 b17
  have b20 : ¬ v 20 := u6x4 (d17833 v h) (neg2 b19) (neg2 b5) b153 (neg2 b21) b189
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b77 : v 77 := u5x1 h.g13.c1446 b20 (neg2 b74) b79 (neg2 b76)
  have b25 : v 25 := u4x3 (d12617 v h) (neg2 b115) b110 b35
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b46 : ¬ v 46 := u9x0 (d17996 v h) (neg2 b25) b27 (neg2 b69) b75 (neg2 b41) b6 b73 (neg2 b3)
  have b48 : ¬ v 48 := u9x0 (d17997 v h) (neg2 b25) b27 (neg2 b69) b75 (neg2 b41) b6 b73 (neg2 b3)
  have b43 : v 43 := u5x0 h.g18.c2269 b73 b46 b75 b48
  have b45 : v 45 := u5x1 h.g18.c2386 b44 b78 b79 b48
  exact u4x4 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d18006 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 77 ∨ ¬ v 25 ∨ ¬ v 35 ∨ ¬ v 21 ∨ v 153 ∨ v 160 ∨ v 124 ∨ v 196 ∨ ¬ v 75 ∨ ¬ v 76 ∨ v 81 ∨ v 189 ∨ v 6 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b19 : v 19 := u8x0 (d17479 v h) (neg2 b69) b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b22 : ¬ v 22 := u6x1 (d17903 v h) (neg2 b19) (neg2 b35) b153 (neg2 b21) b189
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b30 : v 30 := u10x9 (d11506 v h) (neg2 b77) b138 b210 b174 b246 b175 b211 b139 b247
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b248 : ¬ v 248 := u5x2 (d17298 v h) b12 (neg2 b69) b246 b247
  have b212 : ¬ v 212 := u5x2 (d17251 v h) b12 (neg2 b69) b211 b210
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d18008 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 77 ∨ ¬ v 35 ∨ ¬ v 21 ∨ v 153 ∨ ¬ v 75 ∨ ¬ v 76 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b22 : ¬ v 22 := u6x1 (d17903 v h) (neg2 b19) (neg2 b35) b153 (neg2 b21) b189
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b20 : v 20 := u5x0 h.g13.c1458 b77 b22 (neg2 b75) (neg2 b76)
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d18009 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 156 ∨ v 101 ∨ v 157 ∨ ¬ v 41 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : ¬ v 42 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41)
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d18010 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 2 ∨ ¬ v 21 ∨ v 153 ∨ ¬ v 34 ∨ v 71 ∨ ¬ v 75 ∨ v 106 ∨ ¬ v 76 ∨ v 81 ∨ v 189 ∨ v 6 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b19 : v 19 := u7x0 (d17516 v h) b5 b160 b124 b196 b106 (neg2 b76)
  have b22 : ¬ v 22 := u6x1 (d17903 v h) (neg2 b19) (neg2 b35) b153 (neg2 b21) b189
  have b77 : v 77 := u8x1 (d18008 v h) (neg2 b19) (neg2 b35) (neg2 b21) b153 (neg2 b75) (neg2 b76) b189
  have b69 : v 69 := u5x1 h.g12.c1374 b18 b22 b71 (neg2 b76)
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  exact u16x16 (d18006 v h) (neg2 b69) (neg2 b77) (neg2 b25) (neg2 b35) (neg2 b21) b153 b160 b124 b196 (neg2 b75) (neg2 b76) b81 b189 b6 (neg2 b3) b18

theorem d18011 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 11 ∨ v 174 ∨ ¬ v 75 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  exact u7x7 (d11504 v h) b11 b210 b174 b246 b175 b211 b247

theorem d18012 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 37 ∨ v 11 ∨ ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 82 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u5x0 h.g17.c2068 b37 (neg2 b82) b79 b80
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d18015 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 43 ∨ ¬ v 69 ∨ v 228 ∨ v 192 ∨ v 120 ∨ ¬ v 70 ∨ v 193 ∨ v 121 ∨ v 229 ∨ v 118 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

end Cached8101.EightSquare
