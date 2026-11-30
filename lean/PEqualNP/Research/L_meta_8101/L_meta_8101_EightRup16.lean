import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup15

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d12557 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 189 ∨ v 153 ∨ v 225 ∨ v 79 ∨ ¬ v 11 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 60 ∨ ¬ v 69 ∨ ¬ v 2 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b61 : ¬ v 61 := u4x3 h.g8.c691 (neg2 b36) (neg2 b37) (neg2 b60)
  have b8 : ¬ v 8 := u15x0 (d12556 v h) b61 (neg2 b36) b189 b153 b225 b79 b22 (neg2 b18) (neg2 b17) (neg2 b3) (neg2 b60) (neg2 b2) b67 (neg2 b232)
  have b16 : v 16 := u5x4 h.g11.c1239 b8 (neg2 b69) b12 b79
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b20 : v 20 := u5x0 h.g13.c1483 (neg2 b73) b22 b79 b24
  have b64 : ¬ v 64 := u4x3 h.g8.c694 (neg2 b36) (neg2 b40) (neg2 b60)
  have b57 : ¬ v 57 := u4x2 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b60)
  exact u5x5 h.g20.c2793 b57 b61 b66 b67 b64

theorem d12558 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 79 ∨ ¬ v 11 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 69 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b16 : v 16 := u5x4 h.g11.c1239 b8 (neg2 b69) b12 b79
  have b24 : v 24 := u5x4 h.g13.c1456 b20 b77 b22 b79
  exact u4x4 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d12559 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 11 ∨ ¬ v 73 ∨ ¬ v 60 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 114 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b186 : ¬ v 186 := u3x0 h.g28.c3669 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b150 : ¬ v 150 := u3x0 h.g25.c3437 (neg2 b78) b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b80 : v 80 := u6x0 (d12555 v h) b79 b22 b12 (neg2 b73) (neg2 b69)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b7 : ¬ v 7 := u9x0 (d12558 v h) b79 (neg2 b11) (neg2 b18) (neg2 b17) (neg2 b69) (neg2 b2) (neg2 b6) (neg2 b232)
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u16x1 (d12557 v h) (neg2 b36) b189 b153 b225 b79 (neg2 b11) (neg2 b18) (neg2 b73) (neg2 b60) (neg2 b69) (neg2 b2) b67 b66 (neg2 b6) (neg2 b232)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d12560 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 229 ∨ v 193 ∨ v 157 ∨ v 148 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 114 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b29 : ¬ v 29 := u14x5 (d12544 v h) (neg2 b79) b229 b193 b157 b148 b190 b226 b154 b26 (neg2 b78) (neg2 b69) (neg2 b6) (neg2 b232)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  exact u5x5 h.g13.c1572 b25 b29 b66 b67 b68

theorem d12561 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 11 ∨ v 79 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 69 ∨ ¬ v 2 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b68 : v 68 := u5x4 h.g13.c1572 b25 b29 b66 b67
  have b80 : ¬ v 80 := u5x4 h.g13.c1573 b25 b29 b66 b67
  have b7 : v 7 := u4x1 (d7917 v h) b79 (neg2 b68) b11
  exact u9x9 (d12553 v h) (neg2 b7) b79 b80 (neg2 b18) (neg2 b73) (neg2 b2) (neg2 b69) (neg2 b6) (neg2 b5)

theorem d12562 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 37 ∨ ¬ v 38 ∨ v 253 ∨ v 189 ∨ v 153 ∨ v 225 ∨ v 58 ∨ v 8 ∨ ¬ v 83 ∨ ¬ v 29 ∨ v 229 ∨ v 193 ∨ v 157 ∨ v 148 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 190 ∨ v 226 ∨ v 154 ∨ v 217 ∨ ¬ v 60 ∨ ¬ v 69 ∨ v 227 ∨ v 155 ∨ v 191 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b181 : ¬ v 181 := u3x0 h.g27.c3634 (neg2 b69) b16
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b34 : ¬ v 34 := u4x2 h.g4.c405 (neg2 b18) (neg2 b24) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g6.c529 (neg2 b29) (neg2 b37) (neg2 b40)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b71 : ¬ v 71 := u9x0 (d11790 v h) b148 b182 b254 b218 b217 b181 b16 b253
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b62 : ¬ v 62 := u4x3 h.g8.c692 (neg2 b36) (neg2 b38) (neg2 b60)
  have b61 : ¬ v 61 := u4x3 h.g8.c691 (neg2 b36) (neg2 b37) (neg2 b60)
  have b64 : ¬ v 64 := u4x3 h.g8.c694 (neg2 b36) (neg2 b40) (neg2 b60)
  exact u5x5 h.g21.c2892 b58 b61 b62 b71 b64

theorem d12563 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 29 ∨ v 11 ∨ v 79 ∨ v 229 ∨ v 193 ∨ v 157 ∨ v 148 ∨ ¬ v 73 ∨ ¬ v 60 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 33 ∨ ¬ v 6 ∨ v 82 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b217 : ¬ v 217 := u4x0 (d10790 v h) (neg2 b6) (neg2 b69) (neg2 b5)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b191 : ¬ v 191 := u3x0 h.g28.c3702 (neg2 b78) b26
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b186 : ¬ v 186 := u3x0 h.g28.c3669 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b150 : ¬ v 150 := u3x0 h.g25.c3437 (neg2 b78) b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b224 : ¬ v 224 := u3x0 h.g30.c3914 (neg2 b68) b1
  have b152 : ¬ v 152 := u3x0 h.g25.c3450 (neg2 b68) b1
  have b188 : ¬ v 188 := u3x0 h.g28.c3682 (neg2 b68) b1
  have b7 : v 7 := u4x1 (d7917 v h) b79 (neg2 b68) b11
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b80 : v 80 := u9x2 (d12553 v h) (neg2 b7) b79 (neg2 b18) (neg2 b73) (neg2 b2) (neg2 b69) (neg2 b6) (neg2 b5)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b24 : ¬ v 24 := u28x0 (d12562 v h) (neg2 b37) (neg2 b38) b253 b189 b153 b225 b58 b8 (neg2 b83) (neg2 b29) b229 b193 b157 b148 (neg2 b18) (neg2 b17) b190 b226 b154 b217 (neg2 b60) (neg2 b69) b227 b155 b191 (neg2 b2) (neg2 b78)
  have b22 : v 22 := u5x2 h.g13.c1483 b20 (neg2 b73) b79 b24
  have b34 : ¬ v 34 := u4x2 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b72 : ¬ v 72 := u5x4 h.g11.c1238 b8 (neg2 b69) b12 b79
  have b120 : v 120 := u8x1 (d12277 v h) (neg2 b80) b156 b119 b155 b154 b26 b118
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b61 : v 61 := u5x1 h.g20.c2881 b58 (neg2 b94) b71 b72
  exact u4x4 h.g8.c691 (neg2 b36) (neg2 b37) (neg2 b60) (neg2 b61)

theorem d12564 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 37 ∨ ¬ v 29 ∨ v 11 ∨ v 79 ∨ v 229 ∨ v 193 ∨ v 157 ∨ v 148 ∨ ¬ v 73 ∨ ¬ v 60 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 33 ∨ ¬ v 6 ∨ v 82 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b217 : ¬ v 217 := u4x0 (d10790 v h) (neg2 b6) (neg2 b69) (neg2 b5)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b191 : ¬ v 191 := u3x0 h.g28.c3702 (neg2 b78) b26
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b186 : ¬ v 186 := u3x0 h.g28.c3669 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b150 : ¬ v 150 := u3x0 h.g25.c3437 (neg2 b78) b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b80 : v 80 := u9x2 (d12553 v h) (neg2 b7) b79 (neg2 b18) (neg2 b73) (neg2 b2) (neg2 b69) (neg2 b6) (neg2 b5)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b24 : ¬ v 24 := u28x0 (d12562 v h) (neg2 b37) (neg2 b38) b253 b189 b153 b225 b58 b8 (neg2 b83) (neg2 b29) b229 b193 b157 b148 (neg2 b18) (neg2 b17) b190 b226 b154 b217 (neg2 b60) (neg2 b69) b227 b155 b191 (neg2 b2) (neg2 b78)
  have b22 : v 22 := u5x2 h.g13.c1483 b20 (neg2 b73) b79 b24
  have b34 : ¬ v 34 := u4x2 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b72 : ¬ v 72 := u5x4 h.g11.c1238 b8 (neg2 b69) b12 b79
  have b120 : v 120 := u8x1 (d12277 v h) (neg2 b80) b156 b119 b155 b154 b26 b118
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b61 : v 61 := u5x1 h.g20.c2881 b58 (neg2 b94) b71 b72
  exact u4x4 h.g8.c691 (neg2 b36) (neg2 b37) (neg2 b60) (neg2 b61)

theorem d12565 (v : Nat → Prop) (h : Inputs v) : v 229 ∨ v 193 ∨ v 157 ∨ v 148 ∨ ¬ v 73 ∨ ¬ v 60 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 82 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b229 : ¬ v 229 := fun z => rejected (Or.inl z)
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b186 : ¬ v 186 := u3x0 h.g28.c3669 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b150 : ¬ v 150 := u3x0 h.g25.c3437 (neg2 b78) b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u12x0 (d12560 v h) b229 b193 b157 b148 (neg2 b2) (neg2 b78) b67 b66 (neg2 b6) b114 (neg2 b232)
  have b11 : ¬ v 11 := u12x1 (d12559 v h) b79 (neg2 b73) (neg2 b60) (neg2 b2) (neg2 b78) b33 b67 b66 (neg2 b6) b114 (neg2 b232)
  have b29 : v 29 := u11x0 (d12561 v h) b11 b79 (neg2 b18) (neg2 b73) (neg2 b69) (neg2 b2) b67 b66 (neg2 b6) (neg2 b232)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b68 : ¬ v 68 := u16x0 (d12563 v h) (neg2 b29) b11 b79 b229 b193 b157 b148 (neg2 b73) (neg2 b60) (neg2 b2) (neg2 b78) b33 (neg2 b6) b82 (neg2 b232)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b7 : ¬ v 7 := u17x0 (d12564 v h) (neg2 b37) (neg2 b29) b11 b79 b229 b193 b157 b148 (neg2 b73) (neg2 b60) (neg2 b2) (neg2 b78) b33 (neg2 b6) b82 (neg2 b232)
  have b80 : v 80 := u4x0 (d7916 v h) b7 b79 b11
  have b15 : v 15 := u4x2 (d7918 v h) b79 b7 b11
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b62 : ¬ v 62 := u4x3 h.g8.c692 (neg2 b36) (neg2 b38) (neg2 b60)
  have b61 : ¬ v 61 := u4x3 h.g8.c691 (neg2 b36) (neg2 b37) (neg2 b60)
  have b57 : v 57 := u5x0 h.g20.c2809 b61 b62 b67 b68
  have b20 : ¬ v 20 := u4x1 h.g5.c479 (neg2 b17) (neg2 b57) (neg2 b60)
  have b8 : ¬ v 8 := u4x1 h.g4.c339 (neg2 b3) (neg2 b57) (neg2 b60)
  have b12 : ¬ v 12 := u11x0 (d12539 v h) b20 b7 b79 b9 (neg2 b18) (neg2 b73) (neg2 b3) (neg2 b2) (neg2 b6) (neg2 b5)
  exact u5x5 h.g11.c1212 b8 b77 b12 b79 b16

theorem d12566 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 11 ∨ v 80 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 69 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : ¬ v 7 := u9x0 (d12553 v h) b79 b80 (neg2 b18) (neg2 b73) (neg2 b2) (neg2 b69) (neg2 b6) (neg2 b5)
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d12567 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 96 ∨ v 157 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 154 ∨ v 155 ∨ v 26 ∨ v 81 ∨ v 82 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b121 : ¬ v 121 := u3x0 h.g23.c3257 (neg2 b96) b58
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  exact u5x5 h.g23.c3258 (neg2 b122) b118 b119 b120 b121

theorem d12568 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ v 157 ∨ ¬ v 73 ∨ ¬ v 60 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 82 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b229 : v 229 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b96 : v 96 := u2x1 h.g31.c3946 (neg2 b229)
  have b80 : ¬ v 80 := u3x1 h.g31.c3950 (neg2 b229) b26
  have b79 : ¬ v 79 := u11x0 (d12567 v h) (neg2 b96) b157 (neg2 b18) (neg2 b17) b154 b155 b26 b81 b82 b25
  have b11 : ¬ v 11 := u12x1 (d12559 v h) b79 (neg2 b73) (neg2 b60) (neg2 b2) (neg2 b78) b33 b67 b66 (neg2 b6) b114 (neg2 b232)
  have b7 : ¬ v 7 := u9x0 (d12553 v h) b79 b80 (neg2 b18) (neg2 b73) (neg2 b2) (neg2 b69) (neg2 b6) (neg2 b5)
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d12569 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 92 ∨ v 157 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 154 ∨ v 155 ∨ v 26 ∨ v 81 ∨ v 82 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b121 : ¬ v 121 := u3x0 h.g23.c3256 (neg2 b92) b50
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  exact u5x5 h.g23.c3258 (neg2 b122) b118 b119 b120 b121

theorem d12570 (v : Nat → Prop) (h : Inputs v) : v 157 ∨ v 148 ∨ ¬ v 73 ∨ ¬ v 60 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 82 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : ¬ v 157 := fun z => rejected (Or.inl z)
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b229 : ¬ v 229 := u12x0 (d12568 v h) b157 (neg2 b73) (neg2 b60) (neg2 b2) (neg2 b78) b33 b67 b66 (neg2 b6) b82 (neg2 b232)
  have b193 : v 193 := u14x1 (d12565 v h) b229 b157 b148 (neg2 b73) (neg2 b60) (neg2 b2) (neg2 b78) b33 b67 b66 (neg2 b6) b82 (neg2 b232)
  have b92 : v 92 := u2x1 h.g28.c3714 (neg2 b193)
  have b80 : ¬ v 80 := u3x1 h.g28.c3718 (neg2 b193) b26
  have b79 : ¬ v 79 := u11x0 (d12569 v h) (neg2 b92) b157 (neg2 b18) (neg2 b17) b154 b155 b26 b81 b82 b25
  have b11 : ¬ v 11 := u12x1 (d12559 v h) b79 (neg2 b73) (neg2 b60) (neg2 b2) (neg2 b78) b33 b67 b66 (neg2 b6) b114 (neg2 b232)
  have b7 : ¬ v 7 := u9x0 (d12553 v h) b79 b80 (neg2 b18) (neg2 b73) (neg2 b2) (neg2 b69) (neg2 b6) (neg2 b5)
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d12571 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 157 ∨ ¬ v 73 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 82 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b191 : ¬ v 191 := u3x0 h.g28.c3702 (neg2 b78) b26
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b186 : ¬ v 186 := u3x0 h.g28.c3669 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b150 : ¬ v 150 := u3x0 h.g25.c3437 (neg2 b78) b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b79 : v 79 := u9x0 (d12566 v h) b11 b80 (neg2 b18) (neg2 b73) (neg2 b69) (neg2 b2) (neg2 b6) (neg2 b5)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b30 : ¬ v 30 := u4x1 h.g6.c527 (neg2 b29) (neg2 b37) (neg2 b38)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b158 : v 158 := u4x1 h.g34.c4365 b122 b194 b230
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  exact u5x5 h.g49.c6892 (neg2 b78) b313 b314 b315 b316

theorem d12572 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 73 ∨ ¬ v 60 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 82 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b11 : v 11 := u11x0 (d12571 v h) (neg2 b157) (neg2 b73) (neg2 b2) (neg2 b78) b33 b67 b66 (neg2 b6) b82 (neg2 b232)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b79 : v 79 := u12x0 (d12559 v h) (neg2 b11) (neg2 b73) (neg2 b60) (neg2 b2) (neg2 b78) b33 b67 b66 (neg2 b6) b114 (neg2 b232)
  have b173 : ¬ v 173 := u3x0 h.g27.c3584 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b211 : ¬ v 211 := u3x0 h.g30.c3835 (neg2 b84) b38
  have b175 : ¬ v 175 := u3x0 h.g27.c3603 (neg2 b84) b38
  have b247 : ¬ v 247 := u3x0 h.g32.c4067 (neg2 b84) b38
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  exact u5x5 h.g49.c6892 (neg2 b78) b313 b314 b315 b316

theorem d12573 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 78 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 82 ∨ v 106 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3470 (neg2 b78) b26
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b110 : v 110 := u4x1 (d9175 v h) b102 b106 b109
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b217 : ¬ v 217 := u4x0 (d10790 v h) (neg2 b6) (neg2 b69) (neg2 b5)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b157 : ¬ v 157 := u11x0 (d12572 v h) (neg2 b73) (neg2 b60) (neg2 b2) (neg2 b78) b33 b67 b66 (neg2 b6) b82 (neg2 b232)
  have b148 : v 148 := u12x1 (d12570 v h) b157 (neg2 b73) (neg2 b60) (neg2 b2) (neg2 b78) b33 b67 b66 (neg2 b6) b82 (neg2 b232)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b147 : v 147 := u4x3 h.g25.c3424 (neg2 b148) b145 b146
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b83 : v 83 := u2x1 h.g25.c3416 (neg2 b147)
  have b253 : ¬ v 253 := u3x0 h.g33.c4098 (neg2 b69) b16
  have b261 : ¬ v 261 := u3x0 h.g45.c6437 (neg2 b148) b16
  have b79 : ¬ v 79 := u3x1 h.g25.c3420 (neg2 b147) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b11 : ¬ v 11 := u12x1 (d12559 v h) b79 (neg2 b73) (neg2 b60) (neg2 b2) (neg2 b78) b33 b67 b66 (neg2 b6) b114 (neg2 b232)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b80 : v 80 := u9x2 (d12566 v h) b79 b11 (neg2 b18) (neg2 b73) (neg2 b69) (neg2 b2) (neg2 b6) (neg2 b5)
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b40 : ¬ v 40 := u4x3 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b34)
  have b255 : ¬ v 255 := u3x0 h.g33.c4117 (neg2 b83) b40
  have b219 : ¬ v 219 := u3x0 h.g30.c3885 (neg2 b83) b40
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b372 : ¬ v 372 := u2x0 h.g54.c7348 b256
  have b371 : ¬ v 371 := u2x0 h.g54.c7340 b220
  exact u5x5 h.g55.c7356 (neg2 b80) b369 b370 b371 b372

theorem d12576 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 1 ∨ v 2 ∨ ¬ v 78 ∨ v 33 ∨ v 67 ∨ v 66 ∨ v 114 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b186 : ¬ v 186 := u3x0 h.g28.c3669 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  exact u5x5 h.g34.c4429 b2 b34 (neg2 b158) b189 b225

theorem d12577 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 57 ∨ v 61 ∨ v 79 ∨ ¬ v 3 ∨ v 59 ∨ ¬ v 70 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b64 : v 64 := u5x4 h.g21.c2955 b59 b61 b74 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b8 : v 8 := u5x0 h.g11.c1203 b77 (neg2 b70) b79 b16
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  exact u4x4 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57) (neg2 b60)

theorem d12578 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 241 ∨ v 61 ∨ v 34 ∨ ¬ v 73 ∨ v 79 ∨ v 1 ∨ ¬ v 3 ∨ v 59 ∨ v 155 ∨ v 2 ∨ v 222 ∨ v 123 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b75 : v 75 := u9x0 (d12577 v h) (neg2 b57) b61 b79 (neg2 b3) b59 (neg2 b70) b74 (neg2 b232)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b96 : ¬ v 96 := u10x0 (d12320 v h) b59 b197 b161 b125 b123 b159 b195 (neg2 b102) (neg2 b232)
  have b95 : ¬ v 95 := u5x3 h.g21.c2956 b59 b61 b74 b76
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  exact u4x4 (d7787 v h) b1 b276 (neg2 b189) b274

theorem d12579 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 34 ∨ v 1 ∨ v 155 ∨ v 2 ∨ v 114 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g25.c3479 (neg2 b156) (neg2 b83) b34

theorem d12580 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 73 ∨ v 79 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 78 ∨ v 123 ∨ v 67 ∨ ¬ v 6 ∨ v 114 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b68 : ¬ v 68 := u6x0 (d12579 v h) b34 b1 b155 b2 b114
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  exact u15x15 (d12578 v h) (neg2 b57) b241 b61 b34 (neg2 b73) b79 b1 (neg2 b3) b59 b155 b2 b222 b123 b19 (neg2 b232)

theorem d12581 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 78 ∨ v 33 ∨ v 67 ∨ v 66 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  exact u4x4 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d12582 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 3 ∨ v 2 ∨ ¬ v 78 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b79 : ¬ v 79 := u9x0 (d12576 v h) b1 b2 (neg2 b78) b33 b67 b66 b114 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3669 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b68 : v 68 := u8x0 (d12581 v h) (neg2 b34) (neg2 b26) (neg2 b78) b33 b67 b66 b25
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b224 : ¬ v 224 := u3x0 h.g30.c3914 (neg2 b68) b1
  have b188 : ¬ v 188 := u3x0 h.g28.c3682 (neg2 b68) b1
  have b107 : ¬ v 107 := u5x3 (d11893 v h) b35 (neg2 b68) b1 (neg2 b232)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b36 : ¬ v 36 := u4x1 h.g8.c681 (neg2 b34) (neg2 b58) (neg2 b60)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  exact u5x5 h.g38.c4926 b7 b36 b44 b189 b225

theorem d12583 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 78 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b33 : ¬ v 33 := u7x0 (d12554 v h) b67 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b2 : ¬ v 2 := u9x0 (d12573 v h) (neg2 b78) b33 b67 b66 (neg2 b6) b82 b106 (neg2 b232)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b79 : ¬ v 79 := u9x0 (d12576 v h) b1 b2 (neg2 b78) b33 b67 b66 b114 b25
  have b34 : ¬ v 34 := u10x0 (d12582 v h) (neg2 b3) b2 (neg2 b78) b33 b67 b66 (neg2 b6) b35 (neg2 b232)
  have b68 : ¬ v 68 := u6x0 (d12579 v h) b34 b1 b155 b2 b114
  have b73 : ¬ v 73 := u12x1 (d12580 v h) b34 b79 (neg2 b3) b2 (neg2 b78) b123 b67 (neg2 b6) b114 b19 (neg2 b232)
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  have b80 : ¬ v 80 := u8x1 (d12509 v h) (neg2 b107) (neg2 b102) b67 b66 (neg2 b6) b35 (neg2 b232)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b60 : v 60 := u5x0 h.g21.c2989 b77 (neg2 b94) b79 b80
  exact u4x4 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57) (neg2 b60)

theorem d12584 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 3 ∨ ¬ v 70 ∨ ¬ v 78 ∨ v 67 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  exact u4x4 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d12585 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 68 ∨ v 3 ∨ v 4 ∨ v 155 ∨ v 2 ∨ v 33 ∨ ¬ v 6 ∨ v 114 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b1 : v 1 := u6x2 (d12579 v h) (neg2 b68) b34 b155 b2 b114
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b225 : ¬ v 225 := u9x0 (d10143 v h) (neg2 b11) b33 b34 (neg2 b6) b4 b3 (neg2 b5) (neg2 b1)
  have b230 : v 230 := u7x4 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 (neg2 b5) (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  exact u7x7 (d10106 v h) (neg2 b230) (neg2 b189) b33 b345 b317 b373 b34

theorem d12586 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 68 ∨ v 153 ∨ ¬ v 262 ∨ ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 70 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 82 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b208 : ¬ v 208 := u5x3 h.g40.c5157 b9 b37 b153 b61
  have b84 : ¬ v 84 := u5x4 h.g15.c1817 b33 b37 b66 b67
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  exact u3x3 h.g32.c4034 (neg2 b242) (neg2 b83) b37

theorem d12587 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : ¬ v 33 := u7x0 (d12554 v h) b67 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b2 : ¬ v 2 := u9x0 (d12573 v h) (neg2 b78) b33 b67 b66 (neg2 b6) b82 b106 (neg2 b232)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b3 : ¬ v 3 := u8x0 (d12583 v h) (neg2 b78) b67 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b68 : v 68 := u7x0 (d12584 v h) b3 (neg2 b70) (neg2 b78) b67 (neg2 b6) (neg2 b232)
  have b34 : v 34 := u10x0 (d12585 v h) (neg2 b68) b3 b4 b155 b2 b33 (neg2 b6) b114 (neg2 b5)
  have b29 : ¬ v 29 := u14x0 (d12586 v h) (neg2 b34) (neg2 b68) b153 (neg2 b262) (neg2 b26) (neg2 b58) (neg2 b70) b33 b67 b66 (neg2 b6) b82 (neg2 b232)
  have b32 : v 32 := u5x4 h.g13.c1574 b25 b29 b66 b67
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b27) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  have b64 : ¬ v 64 := u4x3 h.g7.c601 (neg2 b26) (neg2 b32) (neg2 b58)
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b220 : ¬ v 220 := u5x3 h.g44.c6132 b15 b40 b153 b64
  have b189 : v 189 := u5x3 h.g44.c6129 b15 b40 b153 b64
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : ¬ v 308 := u3x0 h.g49.c6825 (neg2 b256) b16
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d12588 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 70 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 82 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b29 : ¬ v 29 := u14x0 (d12586 v h) (neg2 b34) (neg2 b68) b153 (neg2 b262) (neg2 b26) (neg2 b58) (neg2 b70) b33 b67 b66 (neg2 b6) b82 (neg2 b232)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b32 : v 32 := u5x4 h.g13.c1574 b25 b29 b66 b67
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b27) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  have b64 : ¬ v 64 := u4x3 h.g7.c601 (neg2 b26) (neg2 b32) (neg2 b58)
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b220 : ¬ v 220 := u5x3 h.g44.c6132 b15 b40 b153 b64
  have b189 : v 189 := u5x3 h.g44.c6129 b15 b40 b153 b64
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : ¬ v 308 := u3x0 h.g49.c6825 (neg2 b256) b16
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d12589 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 156 ∨ ¬ v 68 ∨ ¬ v 102 ∨ v 110 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b80 : v 80 := u7x2 (d12526 v h) b26 (neg2 b68) (neg2 b102) (neg2 b6) b114 (neg2 b232)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b107 : ¬ v 107 := u8x0 (d12509 v h) (neg2 b80) (neg2 b102) b67 b66 (neg2 b6) b35 (neg2 b232)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d12590 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 3 ∨ ¬ v 68 ∨ ¬ v 102 ∨ v 110 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b26 : v 26 := u10x0 (d12589 v h) (neg2 b156) (neg2 b68) (neg2 b102) b110 b67 b66 (neg2 b6) b35 (neg2 b232)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b34 : ¬ v 34 := u12x1 (d12588 v h) (neg2 b26) b3 (neg2 b68) (neg2 b58) (neg2 b70) b33 b67 b66 (neg2 b6) b82 (neg2 b232)
  exact u10x10 (d12585 v h) b34 (neg2 b68) b3 b4 b155 b2 b33 (neg2 b6) b114 (neg2 b5)

theorem d12591 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 68 ∨ v 110 ∨ v 35 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b115 : v 115 := u4x3 (d8545 v h) b1 (neg2 b68) b114
  have b107 : ¬ v 107 := u5x3 (d11893 v h) b35 (neg2 b68) b1 (neg2 b232)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d12592 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 102 ∨ v 110 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b1 : v 1 := u5x0 (d12591 v h) (neg2 b68) b110 b35 (neg2 b232)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  exact u11x11 (d12590 v h) b2 b3 (neg2 b68) (neg2 b102) b110 b33 b67 b66 (neg2 b6) b35 (neg2 b232)

theorem d12593 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 102 ∨ v 78 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u4x3 h.g13.c1517 b77 b78 b79
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b107 : ¬ v 107 := u8x0 (d12509 v h) (neg2 b80) (neg2 b102) b67 b66 (neg2 b6) b35 (neg2 b232)
  exact u2x2 (d7536 v h) (neg2 b112) b107

theorem d12594 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 105 ∨ v 2 ∨ ¬ v 84 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 29 ∨ v 68 ∨ v 155 ∨ ¬ v 58 ∨ ¬ v 70 ∨ v 145 ∨ v 67 ∨ v 146 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b145 : ¬ v 145 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b26 : v 26 := u3x2 h.g25.c3478 (neg2 b156) (neg2 b79)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  have b148 : ¬ v 148 := u4x0 h.g25.c3424 b145 b146 b147
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b75 : ¬ v 75 := u6x2 (d12310 v h) b18 b157 b155 (neg2 b158) (neg2 b73)
  have b64 : v 64 := u5x4 h.g21.c2955 b59 b61 b74 b75
  have b32 : ¬ v 32 := u4x1 h.g7.c601 (neg2 b26) (neg2 b58) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c343 (neg2 b3) (neg2 b57) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b217 : ¬ v 217 := u3x0 h.g30.c3867 (neg2 b73) b24
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d12595 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 2 ∨ v 162 ∨ v 198 ∨ ¬ v 116 ∨ ¬ v 79 ∨ ¬ v 37 ∨ ¬ v 29 ∨ v 68 ∨ ¬ v 102 ∨ v 145 ∨ v 123 ∨ v 67 ∨ ¬ v 6 ∨ v 146 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b145 : ¬ v 145 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b3 : v 3 := u5x0 h.g10.c1093 b10 (neg2 b70) b67 b68
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b34 : v 34 := u16x0 (d12594 v h) (neg2 b105) b2 (neg2 b84) (neg2 b79) (neg2 b3) (neg2 b29) b68 b155 (neg2 b58) (neg2 b70) b145 b67 b146 b74 (neg2 b232)
  have b26 : ¬ v 26 := u4x0 h.g6.c514 (neg2 b29) (neg2 b34) (neg2 b37)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b75 : v 75 := u5x3 h.g21.c2953 b59 b61 b74 b76
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  exact u11x11 (d12239 v h) (neg2 b102) b198 b162 b126 b197 b161 b125 b123 b159 b195 (neg2 b232)

theorem d12596 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 126 ∨ ¬ v 75 ∨ v 162 ∨ v 198 ∨ ¬ v 102 ∨ v 123 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  exact u11x11 (d12239 v h) (neg2 b102) b198 b162 b126 b197 b161 b125 b123 b159 b195 (neg2 b232)

theorem d12597 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 75 ∨ v 2 ∨ v 162 ∨ v 198 ∨ ¬ v 116 ∨ ¬ v 79 ∨ v 68 ∨ ¬ v 102 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b3 : v 3 := u5x0 h.g10.c1093 b10 (neg2 b70) b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b26 : ¬ v 26 := u4x0 h.g6.c514 (neg2 b29) (neg2 b34) (neg2 b37)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b73 : ¬ v 73 := u9x0 (d12596 v h) b126 (neg2 b75) b162 b198 (neg2 b102) b123 b19 (neg2 b232)
  have b18 : v 18 := u8x0 (d10651 v h) b59 (neg2 b57) b155 b73 b43 (neg2 b41) b2
  have b17 : v 17 := u7x5 (d8403 v h) b68 b33 b66 (neg2 b34) (neg2 b18) b67
  exact u4x4 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57) (neg2 b58)

theorem d12598 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 162 ∨ v 198 ∨ ¬ v 116 ∨ ¬ v 79 ∨ v 68 ∨ v 78 ∨ v 33 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 146 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b3 : v 3 := u5x0 h.g10.c1093 b10 (neg2 b70) b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b105 : ¬ v 105 := u17x0 (d12595 v h) b2 b162 b198 (neg2 b116) (neg2 b79) (neg2 b37) (neg2 b29) b68 (neg2 b102) b145 b123 b67 (neg2 b6) b146 b19 (neg2 b232)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b34 : ¬ v 34 := u15x0 (d12597 v h) (neg2 b75) b2 b162 b198 (neg2 b116) (neg2 b79) b68 (neg2 b102) b33 b67 b66 (neg2 b6) b19 (neg2 b232)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b26 : v 26 := u3x2 h.g25.c3478 (neg2 b156) (neg2 b79)
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b8 : ¬ v 8 := u7x1 (d12471 v h) (neg2 b87) (neg2 b6) (neg2 b107) b78 b80 b77
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  have b63 : v 63 := u5x3 h.g21.c2995 b60 b77 (neg2 b94) b80
  exact u4x4 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57) (neg2 b63)

theorem d12599 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 58 ∨ v 78 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b63 : v 63 := u5x3 h.g21.c2995 b60 b77 (neg2 b94) b80
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  exact u4x4 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58) (neg2 b63)

theorem d12600 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 157 ∨ v 34 ∨ v 18 ∨ v 197 ∨ ¬ v 20 ∨ v 156 ∨ v 26 ∨ v 198 ∨ ¬ v 3 ∨ v 155 ∨ v 196 ∨ ¬ v 6 ∨ v 269 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b195 : ¬ v 195 := u3x0 h.g28.c3729 (neg2 b85) b43
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b235 : v 235 := u5x4 h.g35.c4510 b18 b34 (neg2 b158) b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b44 : v 44 := u5x0 (d10432 v h) (neg2 b127) b43 (neg2 b204) (neg2 b235)
  exact u4x4 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d12601 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ v 18 ∨ v 161 ∨ v 120 ∨ v 59 ∨ ¬ v 84 ∨ ¬ v 3 ∨ ¬ v 37 ∨ v 68 ∨ v 160 ∨ v 118 ∨ v 67 ∨ ¬ v 6 ∨ v 119 ∨ v 35 ∨ v 74 ∨ v 19 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b73 : ¬ v 73 := u3x1 h.g26.c3494 (neg2 b159) b19
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b61 : ¬ v 61 := u4x2 h.g8.c696 (neg2 b37) (neg2 b39) (neg2 b63)
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  exact u4x4 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b57) (neg2 b63)

theorem d12602 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 20 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 78 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  exact u4x4 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41) (neg2 b47)

theorem d12603 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 158 ∨ v 18 ∨ v 197 ∨ ¬ v 20 ∨ v 156 ∨ v 26 ∨ v 198 ∨ ¬ v 84 ∨ ¬ v 3 ∨ v 155 ∨ v 196 ∨ ¬ v 6 ∨ v 269 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  exact u14x14 (d12600 v h) (neg2 b158) b157 b34 b18 b197 (neg2 b20) b156 b26 b198 (neg2 b3) b155 b196 (neg2 b6) b269

theorem d12604 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 37 ∨ v 68 ∨ ¬ v 58 ∨ ¬ v 70 ∨ v 78 ∨ v 67 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b13 : ¬ v 13 := u7x1 (d12388 v h) (neg2 b2) (neg2 b34) b80 b77 b78 (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b57 : v 57 := u5x0 h.g20.c2800 b61 (neg2 b94) b67 b68
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b63 : v 63 := u5x3 h.g21.c2995 b60 b77 (neg2 b94) b80
  exact u4x4 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57) (neg2 b63)

theorem d12605 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 18 ∨ ¬ v 20 ∨ v 34 ∨ v 156 ∨ v 26 ∨ ¬ v 84 ∨ ¬ v 3 ∨ v 155 ∨ v 196 ∨ ¬ v 6 ∨ v 35 ∨ v 74 ∨ v 19 ∨ v 269 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b197 : v 197 := u14x3 (d12603 v h) b34 (neg2 b158) b18 (neg2 b20) b156 b26 b198 (neg2 b84) (neg2 b3) b155 b196 (neg2 b6) b269
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b75 : ¬ v 75 := u3x1 h.g28.c3742 (neg2 b197) b19
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  exact u5x5 h.g16.c1925 b35 b73 b74 b75 (neg2 b84)

theorem d12606 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : ¬ v 33 := u7x0 (d12554 v h) b67 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b78 : ¬ v 78 := u7x0 (d12587 v h) b67 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b79 : v 79 := u8x0 (d12593 v h) (neg2 b102) b78 b67 b66 (neg2 b6) b35 (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b68 : ¬ v 68 := u9x0 (d12592 v h) (neg2 b102) b110 b33 b67 b66 (neg2 b6) b35 (neg2 b232)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b3 : v 3 := u5x0 h.g10.c1093 b10 (neg2 b70) b67 b68
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b2 : v 2 := u14x0 (d12598 v h) b162 b198 (neg2 b116) (neg2 b79) b68 b78 b33 b67 b66 (neg2 b6) b146 b19 (neg2 b232)
  have b34 : ¬ v 34 := u12x0 (d12604 v h) (neg2 b2) b80 (neg2 b3) (neg2 b37) b68 (neg2 b58) (neg2 b70) b78 b67 (neg2 b6) (neg2 b232)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b160 : ¬ v 160 := u3x0 (d11878 v h) (neg2 b102) (neg2 b232)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b18 : ¬ v 18 := u7x0 (d12599 v h) (neg2 b20) (neg2 b2) b80 (neg2 b58) b78 (neg2 b232)
  have b158 : ¬ v 158 := u15x0 (d12605 v h) b18 (neg2 b20) b34 b156 b26 (neg2 b84) (neg2 b3) b155 b196 (neg2 b6) b35 b74 b19 b269
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b161 : v 161 := u18x2 (d12601 v h) b262 b18 b120 b59 (neg2 b84) (neg2 b3) (neg2 b37) b68 b160 b118 b67 (neg2 b6) b119 b35 b74 b19 (neg2 b94)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b73 : v 73 := u5x1 h.g16.c1925 b35 b74 b75 (neg2 b84)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b41 : ¬ v 41 := u4x2 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b44)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  exact u4x4 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44) (neg2 b45)

theorem d12607 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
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
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b33 : ¬ v 33 := u7x0 (d12554 v h) b67 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b78 : ¬ v 78 := u7x0 (d12587 v h) b67 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b68 : ¬ v 68 := u9x0 (d12592 v h) (neg2 b102) b110 b33 b67 b66 (neg2 b6) b35 (neg2 b232)
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b3 : v 3 := u5x0 h.g10.c1093 b10 (neg2 b70) b67 b68
  have b79 : v 79 := u8x0 (d12593 v h) (neg2 b102) b78 b67 b66 (neg2 b6) b35 (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b2 : v 2 := u14x0 (d12598 v h) b162 b198 (neg2 b116) (neg2 b79) b68 b78 b33 b67 b66 (neg2 b6) b146 b19 (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b34 : ¬ v 34 := u12x0 (d12604 v h) (neg2 b2) b80 (neg2 b3) (neg2 b37) b68 (neg2 b58) (neg2 b70) b78 b67 (neg2 b6) (neg2 b232)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b20 : ¬ v 20 := u7x0 (d12606 v h) b67 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u5x1 h.g16.c1925 b35 b74 b75 (neg2 b84)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b200 : ¬ v 200 := u3x0 h.g29.c3759 (neg2 b73) b20
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b8 : v 8 := u5x0 h.g11.c1198 b77 b78 b14 b80
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  have b51 : ¬ v 51 := u8x0 (d12459 v h) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b90 : ¬ v 90 := u3x1 h.g31.c3970 (neg2 b232) b51
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b57 : ¬ v 57 := u4x2 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b60)
  have b201 : ¬ v 201 := u2x0 h.g29.c3764 b90
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b61 : v 61 := u5x1 h.g20.c2800 b57 (neg2 b94) b67 b68
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b122 : v 122 := u5x1 h.g43.c5829 b14 b158 b194 b230
  have b36 : ¬ v 36 := u4x0 h.g8.c691 (neg2 b37) (neg2 b60) (neg2 b61)
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b271 : v 271 := u5x4 (d10668 v h) b267 b20 b265 b269
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d12608 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 84 ∨ v 3 ∨ v 209 ∨ v 245 ∨ v 113 ∨ ¬ v 29 ∨ v 80 ∨ v 155 ∨ ¬ v 58 ∨ ¬ v 70 ∨ v 78 ∨ ¬ v 67 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b7 : v 7 := u4x2 (d7901 v h) b80 b78 (neg2 b67)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b30 : v 30 := u9x8 (d12152 v h) b3 b115 b26 b4 b113 b155 b10 (neg2 b70)
  have b95 : ¬ v 95 := u5x3 h.g21.c2983 b60 b77 b78 b80
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b174 : ¬ v 174 := u3x0 h.g27.c3591 (neg2 b67) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  exact u9x9 (d11333 v h) (neg2 b84) b140 b173 b174 b246 b245 b38 b210 b209

theorem d12609 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 29 ∨ v 80 ∨ v 78 ∨ ¬ v 67 ∨ ¬ v 6 ∨ v 35 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b7 : v 7 := u4x2 (d7901 v h) b80 b78 (neg2 b67)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b59 : ¬ v 59 := u8x0 (d12259 v h) (neg2 b7) (neg2 b5) (neg2 b14) b77 b80 (neg2 b6) (neg2 b94)
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b89 : ¬ v 89 := u3x1 h.g22.c3133 (neg2 b105) b51
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b3 : ¬ v 3 := u4x0 h.g2.c202 (neg2 b14) (neg2 b17) (neg2 b23)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b2 : ¬ v 2 := u16x0 (d12608 v h) (neg2 b37) (neg2 b84) b3 b209 b245 b113 (neg2 b29) b80 b155 (neg2 b58) (neg2 b70) b78 (neg2 b67) (neg2 b6) (neg2 b232)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b26 : v 26 := u7x3 (d12376 v h) b71 b2 b72 (neg2 b27) (neg2 b5) b69
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  exact u3x3 h.g26.c3487 (neg2 b157) (neg2 b84) b34

theorem d12610 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 157 ∨ v 2 ∨ v 3 ∨ ¬ v 20 ∨ ¬ v 14 ∨ v 71 ∨ v 206 ∨ v 170 ∨ v 242 ∨ v 10 ∨ ¬ v 7 ∨ ¬ v 29 ∨ ¬ v 70 ∨ v 35 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b37 : v 37 := u9x8 (d10768 v h) (neg2 b84) b206 b170 b242 b241 b205 b169 b136
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b26 : ¬ v 26 := u4x0 h.g6.c514 (neg2 b29) (neg2 b34) (neg2 b37)
  have b72 : v 72 := u7x2 (d12376 v h) b71 b2 b26 (neg2 b27) (neg2 b5) b69
  have b1 : v 1 := u5x2 (d11874 v h) (neg2 b72) b10 b3 (neg2 b70)
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  exact u5x5 h.g16.c1931 b35 b73 b74 b39 (neg2 b84)

theorem d12611 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 289 ∨ v 59 ∨ v 242 ∨ v 241 ∨ v 115 ∨ v 196 ∨ ¬ v 67 ∨ v 114 ∨ v 35 ∨ v 106 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b1 : v 1 := u4x0 (d7748 v h) b116 b114 (neg2 b67)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b195 : ¬ v 195 := u3x0 h.g28.c3728 (neg2 b81) b35
  have b105 : ¬ v 105 := u3x0 h.g22.c3131 (neg2 b81) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b291 : v 291 := u4x3 h.g47.c6685 (neg2 b81) b289 b290
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b244 : v 244 := u2x1 h.g47.c6677 (neg2 b291)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b96 : v 96 := u2x1 h.g32.c4037 (neg2 b243)
  exact u3x3 h.g29.c3754 (neg2 b198) (neg2 b96) b59

theorem d12612 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 84 ∨ v 3 ∨ ¬ v 20 ∨ ¬ v 14 ∨ v 71 ∨ v 10 ∨ ¬ v 7 ∨ ¬ v 29 ∨ v 155 ∨ ¬ v 70 ∨ ¬ v 67 ∨ v 35 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b157 : ¬ v 157 := u17x1 (d12610 v h) (neg2 b84) b2 b3 (neg2 b20) (neg2 b14) b71 b206 b170 b242 b10 (neg2 b7) (neg2 b29) (neg2 b70) b35 b74 (neg2 b232)
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d12613 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 20 ∨ v 59 ∨ ¬ v 14 ∨ v 71 ∨ v 10 ∨ ¬ v 29 ∨ v 80 ∨ v 155 ∨ v 78 ∨ ¬ v 67 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b7 : v 7 := u4x2 (d7901 v h) b80 b78 (neg2 b67)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b289 : ¬ v 289 := u2x0 h.g47.c6661 b172
  have b116 : v 116 := u12x0 (d12611 v h) b289 b59 b242 b241 b115 b196 (neg2 b67) b114 b35 b106 b19
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b37 : v 37 := u9x8 (d10768 v h) (neg2 b84) b206 b170 b242 b241 b205 b169 b136
  have b2 : v 2 := u15x0 (d12612 v h) (neg2 b84) b3 (neg2 b20) (neg2 b14) b71 b10 (neg2 b7) (neg2 b29) b155 (neg2 b70) (neg2 b67) b35 b74 (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b95 : ¬ v 95 := u5x3 h.g21.c2983 b60 b77 b78 b80
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b174 : ¬ v 174 := u3x0 h.g27.c3591 (neg2 b67) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  exact u9x9 (d11333 v h) (neg2 b84) b140 b173 b174 b246 b245 b38 b210 b209

theorem d12614 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 116 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 51 ∨ ¬ v 14 ∨ v 80 ∨ v 78 ∨ v 74 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b52 : v 52 := u5x0 h.g20.c2661 b77 b78 b55 b80
  have b73 : v 73 := u5x1 h.g19.c2581 b51 b74 b55 (neg2 b92)
  have b17 : ¬ v 17 := u4x0 h.g5.c451 (neg2 b20) (neg2 b49) (neg2 b52)
  exact u2x2 (d7926 v h) (neg2 b73) b17

theorem d12615 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 208 ∨ v 118 ∨ ¬ v 116 ∨ ¬ v 3 ∨ ¬ v 20 ∨ v 170 ∨ v 242 ∨ v 136 ∨ v 10 ∨ ¬ v 7 ∨ v 80 ∨ v 78 ∨ ¬ v 6 ∨ v 119 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b63 : v 63 := u5x3 h.g21.c2995 b60 b77 (neg2 b94) b80
  have b57 : ¬ v 57 := u4x2 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b63)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b172 : v 172 := u4x1 h.g39.c5097 b136 b208 b244
  have b262 : ¬ v 262 := u3x0 h.g45.c6442 (neg2 b172) b10
  have b171 : v 171 := u4x3 h.g27.c3581 (neg2 b172) b169 b170
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b88 : v 88 := u2x1 h.g27.c3573 (neg2 b171)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b17 : ¬ v 17 := u8x0 (d12602 v h) (neg2 b41) (neg2 b20) b80 (neg2 b3) (neg2 b70) b78 b77
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  exact u5x5 h.g18.c2255 b43 b73 b74 b47 b76

theorem d12616 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 68 ∨ v 78 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b67 : v 67 := u6x0 (d12607 v h) b66 (neg2 b6) b35 b19 (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b7 : v 7 := u4x2 (d7901 v h) b80 b78 (neg2 b67)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b59 : ¬ v 59 := u8x0 (d12259 v h) (neg2 b7) (neg2 b5) (neg2 b14) b77 b80 (neg2 b6) (neg2 b94)
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b90 : ¬ v 90 := u3x1 h.g31.c3970 (neg2 b232) b51
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b20 : v 20 := u9x0 (d12609 v h) (neg2 b29) b80 b78 (neg2 b67) (neg2 b6) b35 b74 (neg2 b232)
  have b3 : v 3 := u14x0 (d12613 v h) (neg2 b20) b59 (neg2 b14) b71 b10 (neg2 b29) b80 b155 b78 (neg2 b67) b35 b19 (neg2 b232)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b116 : v 116 := u4x1 (d7748 v h) b1 b114 (neg2 b67)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b33 : ¬ v 33 := u9x5 (d12523 v h) (neg2 b14) (neg2 b84) (neg2 b3) b78 b80 b35 b74 b77
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b92 : ¬ v 92 := u10x0 (d12614 v h) (neg2 b116) (neg2 b3) (neg2 b20) b51 (neg2 b14) b80 b78 b74 b77
  have b207 : ¬ v 207 := u2x0 h.g29.c3805 b92
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  have b2 : ¬ v 2 := u17x0 (d12615 v h) b208 b118 (neg2 b116) (neg2 b3) (neg2 b20) b170 b242 b136 b10 (neg2 b7) b80 b78 (neg2 b6) b119 b74 (neg2 b232)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b330 : ¬ v 330 := u3x0 h.g51.c7003 (neg2 b158) b2
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b332 : v 332 := u5x4 h.g51.c7025 (neg2 b67) b329 b330 b331
  exact u3x3 h.g51.c7022 (neg2 b332) (neg2 b244) b9

theorem d12617 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 110 ∨ v 35 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d12618 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 115 ∨ v 155 ∨ ¬ v 58 ∨ ¬ v 67 ∨ ¬ v 6 ∨ v 82 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b1 : v 1 := u4x0 (d7748 v h) b116 b114 (neg2 b67)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b120 : ¬ v 120 := u3x0 h.g23.c3243 (neg2 b67) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b26 : v 26 := u8x6 (d12277 v h) (neg2 b80) b120 b156 b119 b155 b154 b118
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b11 : v 11 := u5x2 h.g9.c807 b2 b69 (neg2 b67) b72
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b326 : v 326 := u4x1 h.g50.c6992 (neg2 b94) b327 b328
  have b57 : v 57 := u2x1 (d8073 v h) (neg2 b326)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b71 : v 71 := u5x3 h.g15.c1861 b34 b69 b38 b72
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b41 : v 41 := u6x1 (d11220 v h) (neg2 b71) b4 b122 b3 b12
  exact u7x7 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)

theorem d12619 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b67 : v 67 := u6x0 (d12607 v h) b66 (neg2 b6) b35 b19 (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b115 : ¬ v 115 := u4x0 (d12617 v h) b110 b35 b25
  have b80 : ¬ v 80 := u8x0 (d12618 v h) b115 b155 (neg2 b58) (neg2 b67) (neg2 b6) b82 (neg2 b232)
  have b68 : v 68 := u8x1 (d12616 v h) b80 b78 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b1 : v 1 := u5x0 (d12591 v h) (neg2 b68) b110 b35 (neg2 b232)
  have b156 : v 156 := u7x1 (d12519 v h) (neg2 b68) b115 b155 (neg2 b6) b114 (neg2 b5)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  exact u3x3 h.g25.c3475 (neg2 b156) (neg2 b67) b2

theorem d12620 (v : Nat → Prop) (h : Inputs v) : v 110 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : ¬ v 110 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u6x0 (d12619 v h) b66 (neg2 b6) b35 b19 (neg2 b232)
  have b67 : v 67 := u6x0 (d12607 v h) b66 (neg2 b6) b35 b19 (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b102 : v 102 := u4x0 (d9175 v h) b110 b106 b109
  have b115 : ¬ v 115 := u4x0 (d12617 v h) b110 b35 b25
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b80 : ¬ v 80 := u8x0 (d12618 v h) b115 b155 (neg2 b58) (neg2 b67) (neg2 b6) b82 (neg2 b232)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b68 : ¬ v 68 := u7x0 (d12519 v h) b156 b115 b155 (neg2 b6) b114 (neg2 b5)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b289 : ¬ v 289 := u2x0 h.g47.c6661 b172
  have b116 : v 116 := u12x0 (d12611 v h) b289 b59 b242 b241 b115 b196 (neg2 b67) b114 b35 b106 b19
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b37 : v 37 := u9x8 (d10768 v h) (neg2 b84) b206 b170 b242 b241 b205 b169 b136
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  exact u4x4 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d12621 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 202 ∨ v 166 ∨ v 238 ∨ v 236 ∨ v 200 ∨ v 164 ∨ ¬ v 157 ∨ v 237 ∨ v 201 ∨ v 165 ∨ ¬ v 58 ∨ ¬ v 60 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inl z))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b36 : ¬ v 36 := u4x1 h.g8.c681 (neg2 b34) (neg2 b58) (neg2 b60)
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  exact u4x4 (d8020 v h) b240 b168 b204 b25

theorem d12622 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 155 ∨ v 80 ∨ v 115 ∨ ¬ v 110 ∨ ¬ v 78 ∨ ¬ v 67 ∨ ¬ v 6 ∨ v 114 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b68 : ¬ v 68 := u7x0 (d12519 v h) b156 b115 b155 (neg2 b6) b114 (neg2 b5)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b28 : ¬ v 28 := u4x1 h.g7.c597 (neg2 b26) (neg2 b58) (neg2 b60)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b11 : v 11 := u4x3 (d7919 v h) b80 b7 (neg2 b67)
  have b238 : ¬ v 238 := u3x0 h.g31.c4005 (neg2 b67) b7
  have b166 : ¬ v 166 := u3x0 h.g26.c3541 (neg2 b67) b7
  have b202 : ¬ v 202 := u3x0 h.g29.c3773 (neg2 b67) b7
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b84 : ¬ v 84 := u14x0 (d12621 v h) b202 b166 b238 b236 b200 b164 (neg2 b157) b237 b201 b165 (neg2 b58) (neg2 b60) b25
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b1 : v 1 := u4x0 (d7748 v h) b116 b114 (neg2 b67)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b326 : v 326 := u4x1 h.g50.c6992 (neg2 b94) b327 b328
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b57 : v 57 := u2x1 (d8073 v h) (neg2 b326)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b36 : ¬ v 36 := u4x1 h.g8.c675 (neg2 b33) (neg2 b57) (neg2 b60)
  have b71 : v 71 := u5x3 h.g15.c1861 b34 b69 b38 b72
  have b79 : v 79 := u5x3 h.g17.c2023 b36 b77 b38 b80
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  exact u4x4 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d12623 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 68 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 60 ∨ ¬ v 78 ∨ ¬ v 67 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b116 : v 116 := u4x1 (d7748 v h) b1 b114 (neg2 b67)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b7 : ¬ v 7 := u4x1 h.g2.c177 (neg2 b2) (neg2 b58) (neg2 b60)
  have b20 : ¬ v 20 := u4x1 h.g5.c485 (neg2 b18) (neg2 b58) (neg2 b60)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b11 : v 11 := u4x3 (d7919 v h) b80 b7 (neg2 b67)
  have b238 : ¬ v 238 := u3x0 h.g31.c4005 (neg2 b67) b7
  have b166 : ¬ v 166 := u3x0 h.g26.c3541 (neg2 b67) b7
  have b202 : ¬ v 202 := u3x0 h.g29.c3773 (neg2 b67) b7
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b79 : v 79 := u6x1 (d12555 v h) b80 b22 b12 (neg2 b73) (neg2 b69)
  have b75 : ¬ v 75 := u5x3 h.g13.c1457 b20 b77 b22 b80
  have b23 : v 23 := u5x3 h.g13.c1487 b20 (neg2 b73) b22 b80
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b63 : ¬ v 63 := u4x3 h.g5.c488 (neg2 b18) (neg2 b23) (neg2 b58)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b8 : v 8 := u5x0 h.g12.c1270 b10 b12 b14 b80
  have b61 : v 61 := u5x1 h.g20.c2797 b57 b66 b63 b68
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b36 : ¬ v 36 := u4x0 h.g8.c691 (neg2 b37) (neg2 b60) (neg2 b61)
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  exact u4x4 (d8020 v h) b240 b168 b204 b25

theorem d12624 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 167 ∨ v 203 ∨ v 202 ∨ v 166 ∨ v 132 ∨ v 200 ∨ v 164 ∨ v 58 ∨ v 26 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  exact u5x5 h.g35.c4530 b26 b132 b168 b204 b58

theorem d12625 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 79 ∨ v 12 ∨ v 58 ∨ v 145 ∨ v 4 ∨ v 26 ∨ v 80 ∨ ¬ v 110 ∨ ¬ v 78 ∨ ¬ v 6 ∨ v 146 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b145 : ¬ v 145 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b61 : ¬ v 61 := u4x3 h.g7.c607 (neg2 b28) (neg2 b29) (neg2 b60)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b27) (neg2 b28)
  have b70 : ¬ v 70 := u3x1 h.g22.c3170 (neg2 b110) b8
  have b71 : ¬ v 71 := u5x3 h.g11.c1213 b8 b77 b12 b80
  have b64 : v 64 := u5x4 h.g20.c2874 b58 b61 b70 b71
  have b96 : ¬ v 96 := u5x4 h.g20.c2882 b58 b61 (neg2 b94) b71
  have b72 : v 72 := u5x4 h.g20.c2872 b58 b61 b70 b71
  have b32 : ¬ v 32 := u4x1 h.g7.c610 (neg2 b28) (neg2 b60) (neg2 b64)
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b148 : v 148 := u14x4 (d12544 v h) (neg2 b79) b229 b193 b157 (neg2 b29) b190 b226 b154 b26 (neg2 b78) (neg2 b69) (neg2 b6) (neg2 b232)
  exact u4x4 h.g25.c3424 (neg2 b148) b145 b146 b147

theorem d12626 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ v 28 ∨ v 202 ∨ v 166 ∨ v 132 ∨ v 200 ∨ v 164 ∨ v 58 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 116 ∨ v 26 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b203 : ¬ v 203 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b167 : v 167 := u11x1 (d12624 v h) b28 b203 b202 b166 b132 b200 b164 b58 b26 (neg2 b78)
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b88 : v 88 := u2x1 h.g26.c3548 (neg2 b167)
  have b42 : v 42 := u5x2 h.g36.c4548 b26 b132 b204 b58
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  exact u4x4 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d12627 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 58 ∨ v 81 ∨ ¬ v 73 ∨ v 68 ∨ ¬ v 2 ∨ v 155 ∨ v 80 ∨ ¬ v 110 ∨ ¬ v 78 ∨ ¬ v 67 ∨ ¬ v 6 ∨ v 82 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b145 : ¬ v 145 := u2x0 h.g25.c3400 b81
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b116 : v 116 := u4x1 (d7748 v h) b1 b114 (neg2 b67)
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b11 : v 11 := u4x3 (d7919 v h) b80 b7 (neg2 b67)
  have b166 : ¬ v 166 := u3x0 h.g26.c3541 (neg2 b67) b7
  have b202 : ¬ v 202 := u3x0 h.g29.c3773 (neg2 b67) b7
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b79 : v 79 := u6x1 (d12555 v h) b80 b22 b12 (neg2 b73) (neg2 b69)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b28 : ¬ v 28 := u14x0 (d12625 v h) (neg2 b29) (neg2 b79) b12 b58 b145 b4 b26 b80 (neg2 b110) (neg2 b78) (neg2 b6) b146 (neg2 b232)
  have b203 : v 203 := u13x0 (d12626 v h) b28 b202 b166 b132 b200 b164 b58 (neg2 b18) (neg2 b17) (neg2 b116) b26 (neg2 b78)
  have b92 : v 92 := u2x1 h.g29.c3780 (neg2 b203)
  have b157 : v 157 := u11x2 (d12569 v h) (neg2 b79) (neg2 b92) (neg2 b18) (neg2 b17) b154 b155 b26 b81 b82 b25
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  exact u4x4 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d12628 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 79 ∨ ¬ v 7 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 81 ∨ v 154 ∨ ¬ v 84 ∨ v 26 ∨ ¬ v 2 ∨ v 155 ∨ v 82 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b203 : v 203 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b92 : v 92 := u2x1 h.g29.c3780 (neg2 b203)
  have b36 : v 36 := u3x2 h.g29.c3785 (neg2 b203) (neg2 b84)
  have b157 : v 157 := u11x2 (d12569 v h) (neg2 b79) (neg2 b92) (neg2 b18) (neg2 b17) b154 b155 b26 b81 b82 b25
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  exact u3x3 h.g26.c3487 (neg2 b157) (neg2 b84) b34

theorem d12629 (v : Nat → Prop) (h : Inputs v) : v 155 ∨ v 80 ∨ v 115 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : ¬ v 155 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b110 : v 110 := u6x0 (d12620 v h) b66 (neg2 b6) b35 b19 (neg2 b232)
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b78 : v 78 := u6x0 (d12619 v h) b66 (neg2 b6) b35 b19 (neg2 b232)
  have b67 : v 67 := u6x0 (d12607 v h) b66 (neg2 b6) b35 b19 (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b2 : v 2 := u10x0 (d12622 v h) b155 b80 b115 (neg2 b110) (neg2 b78) (neg2 b67) (neg2 b6) b114 (neg2 b232)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b116 : v 116 := u4x1 (d7748 v h) b1 b114 (neg2 b67)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b102 : ¬ v 102 := u3x0 h.g22.c3105 (neg2 b78) b26
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b58 : ¬ v 58 := u12x0 (d12623 v h) b68 (neg2 b2) b80 (neg2 b60) (neg2 b78) (neg2 b67) b66 (neg2 b6) b35 b74 (neg2 b232)
  have b7 : v 7 := u14x0 (d12627 v h) b58 b81 (neg2 b73) b68 (neg2 b2) b155 b80 (neg2 b110) (neg2 b78) (neg2 b67) (neg2 b6) b82 (neg2 b232)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b79 : v 79 := u9x1 (d12553 v h) (neg2 b7) b80 (neg2 b18) (neg2 b73) (neg2 b2) (neg2 b69) (neg2 b6) (neg2 b5)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b164 : ¬ v 164 := u3x0 h.g26.c3526 (neg2 b69) b8
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b203 : ¬ v 203 := u13x0 (d12628 v h) (neg2 b79) (neg2 b7) (neg2 b18) (neg2 b17) b81 b154 (neg2 b84) b26 (neg2 b2) b155 b82 b25
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b132 : v 132 := u13x4 (d12626 v h) b203 b28 b202 b166 b200 b164 b58 (neg2 b18) (neg2 b17) (neg2 b116) b26 (neg2 b78)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b265 : ¬ v 265 := u3x0 h.g45.c6466 (neg2 b132) b20
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : v 267 := u5x0 (d10668 v h) b20 b265 b269 b271
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b240 : v 240 := u4x0 (d8020 v h) b168 b204 b25
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  exact u5x5 h.g47.c6627 (neg2 b73) b281 b282 b283 b284

theorem d12630 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 78 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b26 : v 26 := u3x2 h.g25.c3470 (neg2 b155) (neg2 b78)
  have b102 : ¬ v 102 := u4x1 (d12145 v h) (neg2 b155) (neg2 b6) (neg2 b232)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  exact u2x2 (d7932 v h) (neg2 b101) b2

theorem d12631 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u6x0 (d12619 v h) b66 (neg2 b6) b35 b19 (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12630 v h) (neg2 b78) (neg2 b6) (neg2 b232)
  have b67 : v 67 := u6x0 (d12607 v h) b66 (neg2 b6) b35 b19 (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b80 : v 80 := u8x1 (d12629 v h) b155 b115 b66 (neg2 b6) b35 b19 (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b58 : ¬ v 58 := u8x3 (d12618 v h) (neg2 b80) b115 b155 (neg2 b67) (neg2 b6) b82 (neg2 b232)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b102 : ¬ v 102 := u3x0 h.g22.c3109 (neg2 b94) b58
  have b101 : ¬ v 101 := u2x0 (d8145 v h) (neg2 b113)
  exact u2x2 (d7933 v h) b101 b102

theorem d12632 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b67 : v 67 := u6x0 (d12607 v h) b66 (neg2 b6) b35 b19 (neg2 b232)
  have b78 : v 78 := u6x0 (d12619 v h) b66 (neg2 b6) b35 b19 (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12630 v h) (neg2 b78) (neg2 b6) (neg2 b232)
  have b115 : v 115 := u6x0 (d12631 v h) b66 (neg2 b6) b35 b19 (neg2 b232)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b1 : v 1 := u3x2 h.g23.c3210 (neg2 b115) (neg2 b67)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b43 : v 43 := u3x2 h.g29.c3753 (neg2 b198) (neg2 b88)
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d12633 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b110 : v 110 := u4x1 (d12617 v h) (neg2 b115) b35 b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b7 : v 7 := u3x2 h.g22.c3169 (neg2 b110) (neg2 b66)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b150 : ¬ v 150 := u3x0 h.g25.c3437 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b186 : ¬ v 186 := u3x0 h.g28.c3669 (neg2 b78) b25
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b59 : ¬ v 59 := u4x2 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b60)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b70 : ¬ v 70 := u3x1 h.g22.c3170 (neg2 b110) b8
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b11 : ¬ v 11 := u9x2 (d12558 v h) (neg2 b7) b79 (neg2 b18) (neg2 b17) (neg2 b69) (neg2 b2) (neg2 b6) (neg2 b232)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b80 : v 80 := u9x2 (d12553 v h) (neg2 b7) b79 (neg2 b18) (neg2 b73) (neg2 b2) (neg2 b69) (neg2 b6) (neg2 b5)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b33 : ¬ v 33 := u13x8 (d12542 v h) (neg2 b83) (neg2 b29) (neg2 b18) (neg2 b73) (neg2 b78) b113 (neg2 b2) (neg2 b69) (neg2 b6) b35 b74 (neg2 b232)
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b148 : v 148 := u17x8 (d12564 v h) (neg2 b7) (neg2 b37) (neg2 b29) b11 b79 b229 b193 b157 (neg2 b73) (neg2 b60) (neg2 b2) (neg2 b78) b33 (neg2 b6) b82 (neg2 b232)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b12 : v 12 := u5x2 h.g11.c1212 b8 b77 b79 b16
  have b22 : v 22 := u5x2 h.g13.c1456 b20 b77 b79 b24
  exact u4x4 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

theorem d12634 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 155 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b66 : v 66 := u5x0 (d12632 v h) (neg2 b6) b35 b19 (neg2 b232)
  have b115 : ¬ v 115 := u6x0 (d12633 v h) (neg2 b66) (neg2 b6) b35 b74 (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b102 : ¬ v 102 := u2x1 h.g56.c7466 (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b110 : v 110 := u4x1 (d9175 v h) b102 b106 b109
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b7 : v 7 := u3x2 h.g22.c3169 (neg2 b110) (neg2 b66)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b81 : ¬ v 81 := u3x1 h.g22.c3131 (neg2 b105) b35
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b164 : ¬ v 164 := u3x0 h.g26.c3526 (neg2 b69) b8
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b79 : v 79 := u9x1 (d12553 v h) (neg2 b7) b80 (neg2 b18) (neg2 b73) (neg2 b2) (neg2 b69) (neg2 b6) (neg2 b5)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b203 : ¬ v 203 := u13x0 (d12628 v h) (neg2 b79) (neg2 b7) (neg2 b18) (neg2 b17) b81 b154 (neg2 b84) b26 (neg2 b2) b155 b82 b25
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b132 : v 132 := u13x4 (d12626 v h) b203 b28 b202 b166 b200 b164 b58 (neg2 b18) (neg2 b17) (neg2 b116) b26 (neg2 b78)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b281 : ¬ v 281 := u3x0 h.g46.c6599 (neg2 b132) b20
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b265 : ¬ v 265 := u3x0 h.g45.c6466 (neg2 b132) b20
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : v 267 := u5x0 (d10668 v h) b20 b265 b269 b271
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b240 : v 240 := u4x0 (d8020 v h) b168 b204 b25
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  exact u5x5 h.g47.c6627 (neg2 b73) b281 b282 b283 b284

theorem d12635 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 69 ∨ ¬ v 73 ∨ v 78 ∨ ¬ v 116 ∨ ¬ v 2 ∨ ¬ v 58 ∨ ¬ v 70 ∨ ¬ v 6 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b63 : v 63 := u5x3 h.g21.c2995 b60 b77 (neg2 b94) b80
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b57 : ¬ v 57 := u4x2 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b63)
  have b20 : v 20 := u5x0 h.g13.c1469 (neg2 b73) b78 b23 b80
  have b41 : ¬ v 41 := u8x1 (d12602 v h) (neg2 b17) (neg2 b20) b80 (neg2 b3) (neg2 b70) b78 b77
  have b92 : ¬ v 92 := u10x0 (d12614 v h) (neg2 b116) (neg2 b3) (neg2 b20) b51 (neg2 b14) b80 b78 b74 b77
  have b204 : v 204 := u4x0 (d8040 v h) b25 b41 b57
  have b203 : ¬ v 203 := u2x0 h.g29.c3780 b92
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d12636 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 73 ∨ v 78 ∨ v 186 ∨ v 222 ∨ v 150 ∨ v 68 ∨ ¬ v 116 ∨ ¬ v 2 ∨ ¬ v 58 ∨ ¬ v 70 ∨ ¬ v 6 ∨ v 35 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b7 : ¬ v 7 := u11x0 (d12635 v h) (neg2 b69) (neg2 b73) b78 (neg2 b116) (neg2 b2) (neg2 b58) (neg2 b70) (neg2 b6) b74 (neg2 b232)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  have b8 : v 8 := u5x0 h.g11.c1198 b77 b78 b14 b80
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b57 : ¬ v 57 := u4x2 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b60)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b33 : ¬ v 33 := u10x7 (d12524 v h) (neg2 b2) (neg2 b8) (neg2 b84) (neg2 b3) b78 b80 (neg2 b58) (neg2 b6) (neg2 b232)
  have b61 : v 61 := u5x1 h.g20.c2806 b57 (neg2 b94) b63 b68
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b224 : ¬ v 224 := u3x0 h.g31.c3918 (neg2 b84) b33
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b36 : ¬ v 36 := u4x0 h.g8.c691 (neg2 b37) (neg2 b60) (neg2 b61)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d12637 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 51 ∨ v 229 ∨ v 193 ∨ v 157 ∨ v 63 ∨ v 31 ∨ v 14 ∨ ¬ v 13 ∨ v 132 ∨ ¬ v 73 ∨ v 228 ∨ v 192 ∨ v 120 ∨ v 156 ∨ v 80 ∨ ¬ v 84 ∨ v 227 ∨ v 191 ∨ v 78 ∨ ¬ v 2 ∨ v 155 ∨ v 119 ∨ v 35 ∨ v 74 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b81 : ¬ v 81 := u5x1 h.g16.c1952 b35 b74 b75 (neg2 b84)
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b122 : v 122 := u5x1 h.g43.c5829 b14 b158 b194 b230
  have b39 : v 39 := u5x1 h.g43.c5883 b14 b158 b194 b230
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b76 : ¬ v 76 := u3x1 h.g23.c3253 (neg2 b121) b18
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b53 : v 53 := u5x1 h.g19.c2628 b51 b74 b75 b76
  have b55 : v 55 := u5x3 h.g43.c5999 b31 b132 b168 b63
  exact u4x4 h.g7.c668 (neg2 b37) (neg2 b39) (neg2 b53) (neg2 b55)

theorem d12638 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 73 ∨ v 80 ∨ ¬ v 84 ∨ v 78 ∨ v 68 ∨ ¬ v 2 ∨ ¬ v 58 ∨ ¬ v 70 ∨ v 155 ∨ ¬ v 6 ∨ v 35 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b67 : ¬ v 67 := u4x3 (d7901 v h) b80 b78 b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b31 : ¬ v 31 := u4x3 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  have b34 : ¬ v 34 := u7x2 (d12388 v h) (neg2 b2) (neg2 b13) b80 b77 b78 (neg2 b58)
  have b8 : v 8 := u5x0 h.g11.c1198 b77 b78 b14 b80
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b51 : ¬ v 51 := u8x0 (d12459 v h) (neg2 b8) (neg2 b13) b80 (neg2 b6) (neg2 b5) b78 b77
  have b20 : v 20 := u26x0 (d12637 v h) b51 b229 b193 b157 b63 b31 b14 (neg2 b13) b132 (neg2 b73) b228 b192 b120 b156 b80 (neg2 b84) b227 b191 b78 (neg2 b2) b155 b119 b35 b74 b77
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b57 : ¬ v 57 := u4x2 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b60)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b61 : v 61 := u5x1 h.g20.c2806 b57 (neg2 b94) b63 b68
  exact u4x4 h.g4.c355 (neg2 b8) (neg2 b10) (neg2 b60) (neg2 b61)

theorem d12639 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 62 ∨ v 12 ∨ ¬ v 38 ∨ v 193 ∨ v 157 ∨ v 71 ∨ v 60 ∨ v 8 ∨ ¬ v 7 ∨ v 69 ∨ ¬ v 73 ∨ v 192 ∨ v 120 ∨ v 156 ∨ v 191 ∨ v 4 ∨ ¬ v 2 ∨ v 155 ∨ v 119 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b36 : v 36 := u5x1 h.g39.c4991 b8 b158 b194 b60
  have b122 : v 122 := u5x1 h.g41.c5506 b12 b158 b194 b62
  have b22 : ¬ v 22 := u4x1 h.g5.c412 (neg2 b20) (neg2 b36) (neg2 b38)
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b72 : v 72 := u5x4 h.g12.c1373 b18 b69 b22 b71
  exact u3x3 h.g23.c3252 (neg2 b121) (neg2 b72) b4

theorem d12640 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 78 ∨ ¬ v 2 ∨ ¬ v 58 ∨ ¬ v 70 ∨ v 155 ∨ ¬ v 66 ∨ ¬ v 6 ∨ v 35 ∨ v 74 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u6x0 (d12633 v h) (neg2 b66) (neg2 b6) b35 b74 (neg2 b232)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b116 : v 116 := u4x1 (d8280 v h) b1 b115 (neg2 b66)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b186 : ¬ v 186 := u3x0 h.g28.c3666 (neg2 b66) b1
  have b222 : ¬ v 222 := u3x0 h.g30.c3898 (neg2 b66) b1
  have b150 : ¬ v 150 := u3x0 h.g25.c3434 (neg2 b66) b1
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b69 : ¬ v 69 := u15x0 (d12636 v h) (neg2 b73) b78 b186 b222 b150 b68 (neg2 b116) (neg2 b2) (neg2 b58) (neg2 b70) (neg2 b6) b35 b74 (neg2 b232)
  have b7 : v 7 := u14x0 (d12638 v h) (neg2 b73) b80 (neg2 b84) b78 b68 (neg2 b2) (neg2 b58) (neg2 b70) b155 (neg2 b6) b35 b74 (neg2 b232)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b63 : v 63 := u5x3 h.g21.c2995 b60 b77 (neg2 b94) b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b250 : ¬ v 250 := u3x0 h.g32.c4080 (neg2 b66) b13
  have b178 : ¬ v 178 := u3x0 h.g27.c3616 (neg2 b66) b13
  have b214 : ¬ v 214 := u3x0 h.g30.c3848 (neg2 b66) b13
  have b39 : v 39 := u6x5 (d11343 v h) (neg2 b84) b250 b214 b178 b13
  have b34 : ¬ v 34 := u4x0 h.g8.c684 (neg2 b39) (neg2 b58) (neg2 b63)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b12 : ¬ v 12 := u4x0 h.g3.c278 (neg2 b14) (neg2 b38) (neg2 b39)
  have b62 : ¬ v 62 := u4x2 h.g8.c698 (neg2 b38) (neg2 b39) (neg2 b63)
  have b20 : ¬ v 20 := u20x0 (d12639 v h) b62 b12 (neg2 b38) b193 b157 b71 b60 b8 (neg2 b7) b69 (neg2 b73) b192 b120 b156 b191 b4 (neg2 b2) b155 b119
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b3 : ¬ v 3 := u4x0 h.g2.c202 (neg2 b14) (neg2 b17) (neg2 b23)
  have b18 : ¬ v 18 := u4x0 h.g5.c488 (neg2 b23) (neg2 b58) (neg2 b63)
  have b21 : ¬ v 21 := u4x0 h.g5.c416 (neg2 b23) (neg2 b37) (neg2 b39)
  have b22 : ¬ v 22 := u4x0 h.g5.c418 (neg2 b23) (neg2 b38) (neg2 b39)
  have b10 : ¬ v 10 := u4x0 h.g3.c276 (neg2 b14) (neg2 b37) (neg2 b39)
  have b72 : ¬ v 72 := u5x0 (d11874 v h) b10 b1 b3 (neg2 b70)
  exact u5x5 h.g12.c1427 b18 b21 b22 b71 b72

theorem d12641 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 69 ∨ v 90 ∨ v 51 ∨ ¬ v 14 ∨ v 71 ∨ v 18 ∨ ¬ v 20 ∨ v 73 ∨ v 80 ∨ v 78 ∨ ¬ v 116 ∨ v 74 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b72 : v 72 := u5x4 h.g12.c1373 b18 b69 b22 b71
  have b76 : ¬ v 76 := u5x4 h.g12.c1374 b18 b69 b22 b71
  have b3 : v 3 := u3x2 h.g23.c3219 (neg2 b116) (neg2 b72)
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  have b92 : ¬ v 92 := u10x0 (d12614 v h) (neg2 b116) (neg2 b3) (neg2 b20) b51 (neg2 b14) b80 b78 b74 b77
  have b49 : ¬ v 49 := u4x2 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b55)
  have b89 : v 89 := u4x0 h.g19.c2411 b90 b91 b92
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d12642 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 36 ∨ v 11 ∨ v 12 ∨ v 210 ∨ v 34 ∨ ¬ v 63 ∨ ¬ v 14 ∨ v 60 ∨ v 8 ∨ v 246 ∨ v 18 ∨ ¬ v 20 ∨ ¬ v 107 ∨ v 156 ∨ ¬ v 116 ∨ v 26 ∨ v 196 ∨ v 155 ∨ ¬ v 6 ∨ v 35 ∨ v 74 ∨ v 19 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b3 : v 3 := u3x2 h.g23.c3219 (neg2 b116) (neg2 b72)
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b158 : ¬ v 158 := u15x0 (d12605 v h) b18 (neg2 b20) b34 b156 b26 (neg2 b84) (neg2 b3) b155 b196 (neg2 b6) b35 b74 b19 b269
  have b57 : ¬ v 57 := u4x2 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b63)
  have b174 : v 174 := u7x2 (d11504 v h) b11 b210 b246 b175 b211 b247
  have b204 : ¬ v 204 := u5x3 h.g39.c4994 b8 b36 b158 b60
  have b87 : v 87 := u2x1 h.g27.c3590 (neg2 b174)
  have b41 : v 41 := u4x2 (d8040 v h) b204 b25 b57
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  exact u4x4 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d12643 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 72 ∨ ¬ v 22 ∨ v 69 ∨ v 71 ∨ ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g5.c468 (neg2 b20) (neg2 b22) (neg2 b52)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d12644 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 90 ∨ v 34 ∨ v 51 ∨ ¬ v 63 ∨ ¬ v 14 ∨ v 60 ∨ v 8 ∨ ¬ v 7 ∨ v 246 ∨ v 18 ∨ v 73 ∨ v 78 ∨ ¬ v 116 ∨ v 26 ∨ ¬ v 2 ∨ v 196 ∨ v 155 ∨ ¬ v 6 ∨ v 35 ∨ v 74 ∨ v 19 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b75 : v 75 := u5x3 h.g16.c1925 b35 b73 b74 (neg2 b84)
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b12 : ¬ v 12 := u4x0 h.g3.c278 (neg2 b14) (neg2 b38) (neg2 b39)
  have b22 : v 22 := u14x0 (d12641 v h) b69 b90 b51 (neg2 b14) b71 b18 (neg2 b20) b73 b80 b78 (neg2 b116) b74 b77
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b36 : ¬ v 36 := u4x2 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b38)
  have b72 : ¬ v 72 := u24x0 (d12642 v h) b36 b11 b12 b210 b34 (neg2 b63) (neg2 b14) b60 b8 b246 b18 (neg2 b20) (neg2 b107) b156 (neg2 b116) b26 b196 b155 (neg2 b6) b35 b74 b19 b25
  have b52 : ¬ v 52 := u8x0 (d12643 v h) b72 (neg2 b22) b69 b71 (neg2 b7) (neg2 b20) (neg2 b2)
  have b44 : v 44 := u5x2 h.g39.c5015 b8 b36 b52 b60
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b46 : ¬ v 46 := u4x3 h.g5.c440 (neg2 b20) (neg2 b22) (neg2 b44)
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d12645 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 155 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b66 : v 66 := u5x0 (d12632 v h) (neg2 b6) b35 b19 (neg2 b232)
  have b101 : ¬ v 101 := u6x0 (d12634 v h) b155 (neg2 b6) b35 b19 (neg2 b232)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b73 : ¬ v 73 := u11x0 (d12640 v h) b78 (neg2 b2) (neg2 b58) (neg2 b70) b155 (neg2 b66) (neg2 b6) b35 b74 (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b115 : ¬ v 115 := u6x0 (d12633 v h) (neg2 b66) (neg2 b6) b35 b74 (neg2 b232)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b116 : v 116 := u4x1 (d8280 v h) b1 b115 (neg2 b66)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b75 : v 75 := u5x3 h.g16.c1925 b35 b73 b74 (neg2 b84)
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b18 : ¬ v 18 := u7x0 (d12599 v h) (neg2 b20) (neg2 b2) b80 (neg2 b58) b78 (neg2 b232)
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b79 : v 79 := u4x2 h.g13.c1517 b77 b78 b80
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b196 : ¬ v 196 := u3x0 (d11749 v h) (neg2 b232) (neg2 b102)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b63 : v 63 := u5x3 h.g21.c2995 b60 b77 (neg2 b94) b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b27)
  have b51 : ¬ v 51 := u7x0 (d12263 v h) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)
  have b34 : ¬ v 34 := u4x0 h.g8.c684 (neg2 b39) (neg2 b58) (neg2 b63)
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b250 : ¬ v 250 := u3x0 h.g32.c4080 (neg2 b66) b13
  have b214 : ¬ v 214 := u3x0 h.g30.c3848 (neg2 b66) b13
  have b90 : ¬ v 90 := u3x1 h.g31.c3970 (neg2 b232) b51
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b69 : v 69 := u23x0 (d12644 v h) b90 b34 b51 (neg2 b63) (neg2 b14) b60 b8 (neg2 b7) b246 b18 b73 b78 (neg2 b116) b26 (neg2 b2) b196 b155 (neg2 b6) b35 b74 b19 b25
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b236 : ¬ v 236 := u3x0 h.g31.c3990 (neg2 b69) b8
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b158 : ¬ v 158 := u15x0 (d12605 v h) b18 (neg2 b20) b34 b156 b26 (neg2 b84) (neg2 b3) b155 b196 (neg2 b6) b35 b74 b19 b269
  have b57 : ¬ v 57 := u4x2 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b63)
  have b92 : ¬ v 92 := u10x0 (d12614 v h) (neg2 b116) (neg2 b3) (neg2 b20) b51 (neg2 b14) b80 b78 b74 b77
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b203 : ¬ v 203 := u2x0 h.g29.c3780 b92
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b132 : ¬ v 132 := u5x1 h.g38.c4964 b8 b158 b194 b60
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b180 : ¬ v 180 := u5x2 h.g43.c6000 b31 b132 b204 b240
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d12646 (v : Nat → Prop) (h : Inputs v) : v 155 ∨ ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : ¬ v 155 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b66 : v 66 := u5x0 (d12632 v h) (neg2 b6) b35 b19 (neg2 b232)
  have b115 : ¬ v 115 := u6x0 (d12633 v h) (neg2 b66) (neg2 b6) b35 b74 (neg2 b232)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b101 : ¬ v 101 := u6x0 (d12634 v h) b155 (neg2 b6) b35 b19 (neg2 b232)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b116 : v 116 := u4x1 (d8280 v h) b1 b115 (neg2 b66)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b73 : ¬ v 73 := u11x0 (d12640 v h) b78 (neg2 b2) (neg2 b58) (neg2 b70) b155 (neg2 b66) (neg2 b6) b35 b74 (neg2 b232)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b75 : v 75 := u5x3 h.g16.c1925 b35 b73 b74 (neg2 b84)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b7 : ¬ v 7 := u6x0 (d12645 v h) b155 (neg2 b6) b35 b19 (neg2 b232)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  have b8 : v 8 := u5x0 h.g11.c1198 b77 b78 b14 b80
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b64 : v 64 := u5x4 h.g21.c2916 b59 b73 (neg2 b94) b63
  have b87 : ¬ v 87 := u7x0 (d12471 v h) (neg2 b8) (neg2 b6) (neg2 b107) b78 b80 b77
  have b15 : ¬ v 15 := u4x1 h.g2.c181 (neg2 b2) (neg2 b58) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g6.c498 (neg2 b20) (neg2 b60) (neg2 b64)
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  exact u6x6 (d8288 v h) b15 b255 b219 b183 b253 (neg2 b66)

theorem d12647 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 35 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b155 : v 155 := u5x0 (d12646 v h) (neg2 b6) b35 b19 (neg2 b232)
  have b102 : ¬ v 102 := u4x1 (d12145 v h) (neg2 b155) (neg2 b6) (neg2 b232)
  have b78 : ¬ v 78 := u4x1 (d12630 v h) (neg2 b155) (neg2 b6) (neg2 b232)
  have b110 : v 110 := u4x1 (d9175 v h) b102 b106 b109
  exact u2x2 h.g22.c3168 (neg2 b110) b78

theorem d12648 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 106 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  exact u3x3 h.g22.c3129 (neg2 b105) (neg2 b69) b6

theorem d12649 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 102 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b6 : v 6 := u3x0 (d12648 v h) b106 (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : v 110 := u4x1 (d9175 v h) b102 b106 b109
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b191 : ¬ v 191 := u3x0 h.g28.c3702 (neg2 b78) b26
  have b155 : ¬ v 155 := u4x0 (d12630 v h) (neg2 b78) (neg2 b6) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b35 : v 35 := u4x1 (d12647 v h) (neg2 b6) b19 (neg2 b232)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g40.c5233 b10 b37 b158 b194 b230

theorem d12650 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 102 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b79 : ¬ v 79 := u4x0 (d12649 v h) b102 b19 (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b6 : v 6 := u3x0 (d12648 v h) b106 (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : v 110 := u4x1 (d9175 v h) b102 b106 b109
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b227 : ¬ v 227 := u3x0 h.g31.c3934 (neg2 b78) b26
  have b191 : ¬ v 191 := u3x0 h.g28.c3702 (neg2 b78) b26
  have b155 : ¬ v 155 := u4x0 (d12630 v h) (neg2 b78) (neg2 b6) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b35 : v 35 := u4x1 (d12647 v h) (neg2 b6) b19 (neg2 b232)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b80 : v 80 := u9x2 (d12553 v h) (neg2 b7) b79 (neg2 b18) (neg2 b73) (neg2 b2) (neg2 b69) (neg2 b6) (neg2 b5)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  exact u5x5 h.g38.c4989 b8 b36 b158 b194 b230

theorem d12651 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 102 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b110 : v 110 := u4x1 (d9175 v h) b102 b106 b109
  have b7 : ¬ v 7 := u4x0 (d12650 v h) b102 b19 (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b79 : ¬ v 79 := u4x0 (d12649 v h) b102 b19 (neg2 b232)
  have b6 : v 6 := u3x0 (d12648 v h) b106 (neg2 b232)
  have b35 : v 35 := u4x1 (d12647 v h) (neg2 b6) b19 (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b11 : ¬ v 11 := u12x1 (d12559 v h) b79 (neg2 b73) (neg2 b60) (neg2 b2) (neg2 b78) b33 b67 b66 (neg2 b6) b114 (neg2 b232)
  have b68 : v 68 := u8x3 (d12482 v h) (neg2 b35) (neg2 b3) (neg2 b29) (neg2 b6) b67 b66 (neg2 b27)
  exact u4x4 (d7917 v h) b79 b7 (neg2 b68) b11

theorem d12652 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 18 ∨ v 79 ∨ ¬ v 69 ∨ ¬ v 2 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b11 : v 11 := u9x1 (d12566 v h) b79 b80 (neg2 b18) (neg2 b73) (neg2 b69) (neg2 b2) (neg2 b6) (neg2 b5)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  exact u6x6 (d12555 v h) b80 b79 b22 b12 (neg2 b73) (neg2 b69)

theorem d12653 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b6 : v 6 := u3x0 (d12648 v h) b106 (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b79 : ¬ v 79 := u4x0 (d12649 v h) b102 b19 (neg2 b232)
  have b80 : ¬ v 80 := u4x0 (d12651 v h) b102 b19 (neg2 b232)
  exact u8x8 (d12652 v h) b80 (neg2 b73) (neg2 b5) (neg2 b18) b79 (neg2 b69) (neg2 b2) (neg2 b6)

theorem d12654 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b102 : v 102 := u3x0 (d12653 v h) b19 (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b6 : v 6 := u3x0 (d12648 v h) b106 (neg2 b232)
  have b35 : v 35 := u4x1 (d12647 v h) (neg2 b6) b19 (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b80 : v 80 := u6x0 (d12346 v h) b77 (neg2 b5) (neg2 b6) (neg2 b35) b78
  have b79 : v 79 := u7x1 (d12455 v h) (neg2 b35) b77 (neg2 b6) (neg2 b70) (neg2 b5) b78
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d12655 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ ¬ v 35 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  exact u4x4 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33) (neg2 b35)

theorem d12656 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 115 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b6 : v 6 := u3x0 (d12648 v h) b106 (neg2 b232)
  have b102 : v 102 := u3x0 (d12653 v h) b19 (neg2 b232)
  have b35 : v 35 := u4x1 (d12647 v h) (neg2 b6) b19 (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b78 : v 78 := u7x6 (d12455 v h) (neg2 b35) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b2 : ¬ v 2 := u3x0 (d12654 v h) b19 (neg2 b232)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b67 : v 67 := u7x4 (d12584 v h) b68 b3 (neg2 b70) (neg2 b78) (neg2 b6) (neg2 b232)
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b11 : v 11 := u5x2 h.g9.c807 b2 b69 (neg2 b67) b72
  exact u4x4 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35) (neg2 b38)

theorem d12657 (v : Nat → Prop) (h : Inputs v) : v 114 ∨ ¬ v 80 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : ¬ v 114 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b6 : v 6 := u3x0 (d12648 v h) b106 (neg2 b232)
  have b35 : v 35 := u4x1 (d12647 v h) (neg2 b6) b19 (neg2 b232)
  have b113 : ¬ v 113 := u3x0 (d12655 v h) (neg2 b35) (neg2 b5)
  have b2 : ¬ v 2 := u3x0 (d12654 v h) b19 (neg2 b232)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b102 : v 102 := u3x0 (d12653 v h) b19 (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b78 : v 78 := u7x6 (d12455 v h) (neg2 b35) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b3 : v 3 := u4x0 (d12656 v h) (neg2 b115) b19 (neg2 b232)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  exact u8x8 (d12482 v h) (neg2 b35) (neg2 b3) (neg2 b29) b68 (neg2 b6) b67 b66 (neg2 b27)

theorem d12658 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u3x0 (d12654 v h) b19 (neg2 b232)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b6 : v 6 := u3x0 (d12648 v h) b106 (neg2 b232)
  have b102 : v 102 := u3x0 (d12653 v h) b19 (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b35 : v 35 := u4x1 (d12647 v h) (neg2 b6) b19 (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b114 : v 114 := u4x0 (d12657 v h) (neg2 b80) b19 (neg2 b232)
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b79 : v 79 := u7x1 (d12455 v h) (neg2 b35) b77 (neg2 b6) (neg2 b70) (neg2 b5) b78
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d12659 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 79 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u3x0 (d12654 v h) b19 (neg2 b232)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b6 : v 6 := u3x0 (d12648 v h) b106 (neg2 b232)
  have b102 : v 102 := u3x0 (d12653 v h) b19 (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b35 : v 35 := u4x1 (d12647 v h) (neg2 b6) b19 (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b80 : ¬ v 80 := u3x0 (d12658 v h) b19 (neg2 b232)
  have b78 : v 78 := u6x5 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) (neg2 b35)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b113 : ¬ v 113 := u3x0 (d12655 v h) (neg2 b35) (neg2 b5)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  exact u8x8 (d12505 v h) b68 (neg2 b6) (neg2 b29) (neg2 b70) b67 (neg2 b35) b66 (neg2 b27)

theorem d12660 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b6 : v 6 := u3x0 (d12648 v h) b106 (neg2 b232)
  have b35 : v 35 := u4x1 (d12647 v h) (neg2 b6) b19 (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b102 : v 102 := u3x0 (d12653 v h) b19 (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b80 : ¬ v 80 := u3x0 (d12658 v h) b19 (neg2 b232)
  have b78 : v 78 := u6x5 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) (neg2 b35)
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b2 : ¬ v 2 := u3x0 (d12654 v h) b19 (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b68 : v 68 := u4x0 (d12659 v h) (neg2 b79) b19 (neg2 b232)
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  exact u10x10 (d12585 v h) b34 (neg2 b68) b3 b4 b155 b2 b33 (neg2 b6) b114 (neg2 b5)

theorem d12661 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : ¬ v 74 := u3x1 h.g31.c3966 (neg2 b232) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b6 : v 6 := u3x0 (d12648 v h) b106 (neg2 b232)
  have b35 : v 35 := u4x1 (d12647 v h) (neg2 b6) b19 (neg2 b232)
  have b102 : v 102 := u3x0 (d12653 v h) b19 (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b80 : ¬ v 80 := u3x0 (d12658 v h) b19 (neg2 b232)
  have b79 : ¬ v 79 := u3x0 (d12660 v h) b19 (neg2 b232)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  exact u4x4 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35) (neg2 b38)

theorem d12662 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 70 ∨ v 79 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  exact u4x4 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35) (neg2 b38)

theorem d12663 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 11 ∨ v 79 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : ¬ v 20 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b24 : v 24 := u5x4 h.g13.c1456 b20 b77 b22 b79
  have b40 : v 40 := u5x4 h.g17.c2025 b36 b77 b38 b79
  exact u4x4 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b35) (neg2 b40)

theorem d12664 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 70 ∨ v 79 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b8 : ¬ v 8 := u6x0 (d12663 v h) (neg2 b11) b79 (neg2 b35) (neg2 b6) (neg2 b232)
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b24 : ¬ v 24 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b19)
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  have b20 : v 20 := u5x0 h.g13.c1456 b77 b22 b79 b24
  have b36 : v 36 := u5x0 h.g17.c2025 b77 b38 b79 b40
  exact u4x4 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35) (neg2 b36)

theorem d12665 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 22 ∨ v 11 ∨ v 79 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b24 : ¬ v 24 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b19)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b20 : v 20 := u5x0 h.g13.c1456 b77 b22 b79 b24
  have b7 : v 7 := u5x0 h.g10.c968 b77 b11 b79 b15
  exact u4x4 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19) (neg2 b20)

theorem d12666 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 11 ∨ ¬ v 70 ∨ v 79 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b16 : ¬ v 16 := u6x0 (d12665 v h) b22 b11 b79 (neg2 b6) (neg2 b232)
  have b8 : v 8 := u5x0 h.g11.c1203 b77 (neg2 b70) b79 b16
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b20 : ¬ v 20 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19)
  have b15 : v 15 := u4x2 (d7918 v h) b79 b7 b11
  have b24 : v 24 := u5x4 h.g13.c1456 b20 b77 b22 b79
  exact u4x4 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19) (neg2 b24)

theorem d12667 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 79 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b113 : ¬ v 113 := u3x0 (d12655 v h) (neg2 b35) (neg2 b5)
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : v 78 := u7x6 (d12455 v h) (neg2 b35) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b80 : v 80 := u6x0 (d12662 v h) (neg2 b70) b79 (neg2 b35) (neg2 b6) (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b11 : ¬ v 11 := u6x0 (d12664 v h) (neg2 b70) b79 (neg2 b35) (neg2 b6) (neg2 b232)
  have b22 : v 22 := u6x0 (d12666 v h) b11 (neg2 b70) b79 (neg2 b6) (neg2 b232)
  have b30 : ¬ v 30 := u4x3 h.g4.c380 (neg2 b19) (neg2 b22) (neg2 b27)
  have b38 : ¬ v 38 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35)
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4059 (neg2 b83) b38
  have b174 : ¬ v 174 := u3x0 h.g27.c3595 (neg2 b83) b38
  have b210 : ¬ v 210 := u3x0 h.g29.c3827 (neg2 b83) b38
  exact u7x7 (d11504 v h) b11 b210 b174 b246 b175 b211 b247

theorem d12668 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b70 : ¬ v 70 := u5x0 (d12667 v h) b79 (neg2 b35) (neg2 b6) (neg2 b232)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  exact u4x4 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59) (neg2 b60)

theorem d12669 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b79 : v 79 := u4x0 (d12668 v h) (neg2 b35) (neg2 b6) (neg2 b232)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b113 : ¬ v 113 := u3x0 (d12655 v h) (neg2 b35) (neg2 b5)
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b118 : ¬ v 118 := u3x0 (d10758 v h) (neg2 b101) (neg2 b3)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b149 : ¬ v 149 := u2x0 (d7945 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b150 : ¬ v 150 := u3x0 h.g25.c3436 (neg2 b74) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b68 : ¬ v 68 := u7x0 (d12519 v h) b156 b115 b155 (neg2 b6) b114 (neg2 b5)
  have b80 : ¬ v 80 := u8x0 (d12277 v h) b120 b156 b119 b155 b154 b26 b118
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b78 : v 78 := u6x5 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) (neg2 b35)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d12671 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 2 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b102 : v 102 := u4x0 (d12669 v h) (neg2 b35) (neg2 b6) (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b79 : v 79 := u4x0 (d12668 v h) (neg2 b35) (neg2 b6) (neg2 b232)
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b26 : ¬ v 26 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b27)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b80 : ¬ v 80 := u8x0 (d12277 v h) b120 b156 b119 b155 b154 b26 b118
  exact u6x6 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) (neg2 b35) b78

theorem d12672 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 18 ∨ v 2 ∨ v 155 ∨ ¬ v 102 ∨ ¬ v 79 ∨ ¬ v 35 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b113 : ¬ v 113 := u3x0 (d12655 v h) (neg2 b35) (neg2 b5)
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  exact u9x9 (d12576 v h) (neg2 b79) b1 b2 (neg2 b78) b33 b67 b66 b114 b25

theorem d12673 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b102 : v 102 := u4x0 (d12669 v h) (neg2 b35) (neg2 b6) (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b79 : v 79 := u4x0 (d12668 v h) (neg2 b35) (neg2 b6) (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b113 : ¬ v 113 := u3x0 (d12655 v h) (neg2 b35) (neg2 b5)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b18 : ¬ v 18 := u5x0 (d12671 v h) b2 (neg2 b35) (neg2 b6) (neg2 b232)
  have b78 : ¬ v 78 := u8x0 (d12672 v h) b18 b2 b155 (neg2 b102) (neg2 b79) (neg2 b35) (neg2 b232)
  have b80 : v 80 := u6x0 (d12346 v h) b77 (neg2 b5) (neg2 b6) (neg2 b35) b78
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b3 : v 3 := u3x2 h.g23.c3203 (neg2 b114) (neg2 b70)
  have b57 : v 57 := u3x2 h.g23.c3208 (neg2 b114) (neg2 b94)
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  exact u8x8 (d12277 v h) (neg2 b80) b120 b156 b119 b155 b154 b26 b118

theorem d12674 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b113 : ¬ v 113 := u3x0 (d12655 v h) (neg2 b35) (neg2 b5)
  have b79 : v 79 := u4x0 (d12668 v h) (neg2 b35) (neg2 b6) (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b102 : v 102 := u4x0 (d12669 v h) (neg2 b35) (neg2 b6) (neg2 b232)
  have b2 : v 2 := u4x0 (d12673 v h) (neg2 b35) (neg2 b6) (neg2 b232)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b80 : v 80 := u6x0 (d12346 v h) b77 (neg2 b5) (neg2 b6) (neg2 b35) b78
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d12675 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 116 ∨ v 74 ∨ v 78 ∨ ¬ v 2 ∨ ¬ v 58 ∨ v 35 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b75 : v 75 := u5x3 h.g16.c1925 b35 b73 b74 (neg2 b84)
  have b63 : v 63 := u5x3 h.g21.c2914 b59 b73 (neg2 b94) b76
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b13 : ¬ v 13 := u4x1 h.g2.c180 (neg2 b2) (neg2 b58) (neg2 b63)
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d12676 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 102 ∨ ¬ v 79 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b35 : ¬ v 35 := u3x0 (d12674 v h) (neg2 b6) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b17 : v 17 := u8x0 (d12675 v h) (neg2 b116) b74 b78 (neg2 b2) (neg2 b58) b35 (neg2 b232)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c380 (neg2 b19) (neg2 b27) (neg2 b30)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b71 : v 71 := u5x3 h.g12.c1373 b18 b69 b22 b72
  have b23 : v 23 := u5x3 h.g12.c1379 b18 b69 b22 b72
  have b75 : ¬ v 75 := u5x3 h.g12.c1376 b18 b69 b22 b72
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b8 : v 8 := u5x0 h.g11.c1195 b77 b78 (neg2 b71) b80
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b225 : ¬ v 225 := u5x0 (d11164 v h) b334 (neg2 b71) b3 b12
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b19) (neg2 b23)
  have b37 : v 37 := u5x1 h.g16.c1979 b35 b74 b75 (neg2 b84)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b189 : v 189 := u5x3 h.g38.c4908 b7 b36 b153 b225
  exact u5x5 (d11161 v h) (neg2 b189) b14 (neg2 b71) b306 b3

theorem d12677 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 116 ∨ v 10 ∨ v 68 ∨ v 26 ∨ v 2 ∨ ¬ v 70 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b71 : ¬ v 71 := u5x3 h.g10.c1096 b3 b10 (neg2 b70) b68
  exact u7x7 (d12376 v h) b71 b2 b72 b26 (neg2 b27) (neg2 b5) b69

theorem d12678 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 21 ∨ v 68 ∨ v 66 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : ¬ v 75 := u5x3 h.g12.c1331 b17 b21 b66 b68
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d12679 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 80 ∨ ¬ v 102 ∨ ¬ v 79 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u5x0 (d12676 v h) (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b35 : ¬ v 35 := u3x0 (d12674 v h) (neg2 b6) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b68 : ¬ v 68 := u7x1 (d12526 v h) b26 b80 (neg2 b102) (neg2 b6) b114 (neg2 b232)
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b17 : v 17 := u5x0 (d12678 v h) b21 b68 b66 b106
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : ¬ v 116 := u8x1 (d12677 v h) b3 b10 b68 b26 b2 (neg2 b70) (neg2 b232)
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d12680 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 3 ∨ v 78 ∨ v 80 ∨ ¬ v 102 ∨ ¬ v 79 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b26 : v 26 := u6x0 (d12679 v h) b80 (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b18 : ¬ v 18 := u4x0 h.g4.c372 (neg2 b19) (neg2 b26) (neg2 b27)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b2 : ¬ v 2 := u5x0 (d12676 v h) (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b35 : ¬ v 35 := u3x0 (d12674 v h) (neg2 b6) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b67 : v 67 := u8x2 (d12480 v h) b68 b3 (neg2 b70) b78 b80 b66 (neg2 b232)
  have b7 : v 7 := u4x2 (d7901 v h) b80 b78 (neg2 b67)
  have b20 : v 20 := u9x0 (d12609 v h) (neg2 b29) b80 b78 (neg2 b67) (neg2 b6) b35 b74 (neg2 b232)
  exact u4x4 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19) (neg2 b20)

theorem d12681 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 110 ∨ v 18 ∨ ¬ v 102 ∨ v 115 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b35 : ¬ v 35 := u3x0 (d12674 v h) (neg2 b6) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b1 : v 1 := u5x0 (d12591 v h) (neg2 b68) b110 b35 (neg2 b232)
  have b156 : v 156 := u7x1 (d12519 v h) (neg2 b68) b115 b155 (neg2 b6) b114 (neg2 b5)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d12682 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 80 ∨ ¬ v 102 ∨ ¬ v 79 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b26 : v 26 := u6x0 (d12679 v h) b80 (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b18 : ¬ v 18 := u4x0 h.g4.c372 (neg2 b19) (neg2 b26) (neg2 b27)
  have b2 : ¬ v 2 := u5x0 (d12676 v h) (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b68 : ¬ v 68 := u7x0 (d12681 v h) b110 b18 (neg2 b102) b115 (neg2 b6) (neg2 b232)
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b3 : v 3 := u8x1 (d12680 v h) b68 b78 b80 (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  exact u5x5 (d12678 v h) b17 b21 b68 b66 b106

theorem d12683 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 102 ∨ ¬ v 79 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u5x0 (d12676 v h) (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b35 : ¬ v 35 := u3x0 (d12674 v h) (neg2 b6) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  exact u4x4 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27) (neg2 b29)

theorem d12684 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 80 ∨ ¬ v 102 ∨ ¬ v 79 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u6x0 (d12682 v h) b80 (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b3 : ¬ v 3 := u6x0 (d12683 v h) (neg2 b78) (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b26 : v 26 := u6x0 (d12679 v h) b80 (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b18 : ¬ v 18 := u4x0 h.g4.c372 (neg2 b19) (neg2 b26) (neg2 b27)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b2 : ¬ v 2 := u5x0 (d12676 v h) (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b35 : ¬ v 35 := u3x0 (d12674 v h) (neg2 b6) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b133 : ¬ v 133 := u2x0 h.g24.c3325 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b67 : v 67 := u7x4 (d12584 v h) b68 b3 (neg2 b70) (neg2 b78) (neg2 b6) (neg2 b232)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b110 : ¬ v 110 := u10x4 (d12622 v h) b2 b155 b80 b115 (neg2 b78) (neg2 b67) (neg2 b6) b114 (neg2 b232)
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b134 : ¬ v 134 := u3x0 h.g24.c3334 (neg2 b67) b9
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b20 : ¬ v 20 := u4x3 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19)
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  exact u5x5 h.g21.c2953 b59 b61 b74 b75 b76

theorem d12685 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 102 ∨ ¬ v 79 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b35 : ¬ v 35 := u3x0 (d12674 v h) (neg2 b6) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b26 : v 26 := u6x0 (d12679 v h) b80 (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b18 : ¬ v 18 := u4x0 h.g4.c372 (neg2 b19) (neg2 b26) (neg2 b27)
  have b68 : v 68 := u6x0 (d12684 v h) b80 (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b1 : v 1 := u4x0 (d8545 v h) (neg2 b68) b114 b115
  have b156 : v 156 := u7x1 (d12519 v h) (neg2 b68) b115 b155 (neg2 b6) b114 (neg2 b5)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d12686 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 79 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b35 : ¬ v 35 := u3x0 (d12674 v h) (neg2 b6) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b2 : ¬ v 2 := u5x0 (d12676 v h) (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b80 : v 80 := u5x0 (d12685 v h) (neg2 b102) (neg2 b79) (neg2 b6) (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : ¬ v 67 := u8x4 (d12618 v h) (neg2 b80) b115 b155 (neg2 b58) (neg2 b6) b82 (neg2 b232)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b107 : ¬ v 107 := u8x0 (d12509 v h) (neg2 b80) (neg2 b102) b67 b66 (neg2 b6) b35 (neg2 b232)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  exact u3x3 h.g22.c3131 (neg2 b105) (neg2 b81) b35

theorem d12687 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b35 : ¬ v 35 := u3x0 (d12674 v h) (neg2 b6) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b102 : ¬ v 102 := u4x0 (d12686 v h) (neg2 b79) (neg2 b6) (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b78 : v 78 := u6x4 (d12443 v h) (neg2 b5) (neg2 b59) (neg2 b74) b80 (neg2 b232)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b63 : v 63 := u10x0 (d12060 v h) b61 b21 b57 b17 (neg2 b19) (neg2 b59) (neg2 b74) b1 (neg2 b94)
  have b23 : v 23 := u5x3 h.g12.c1343 b17 b21 (neg2 b74) b68
  exact u4x4 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59) (neg2 b63)

theorem d12688 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 111 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b18 : ¬ v 18 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b19)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b60 : v 60 := u3x2 h.g22.c3175 (neg2 b110) (neg2 b94)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  exact u4x4 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59) (neg2 b60)

theorem d12689 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 20 ∨ v 7 ∨ v 79 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  exact u4x4 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19) (neg2 b22)

theorem d12690 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b79 : ¬ v 79 := u3x0 (d12687 v h) (neg2 b6) (neg2 b232)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b102 : v 102 := u3x0 (d12688 v h) b111 (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b78 : v 78 := u7x5 (d12463 v h) b79 (neg2 b6) (neg2 b70) (neg2 b19) (neg2 b5) b77
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b18 : ¬ v 18 := u4x0 h.g4.c372 (neg2 b19) (neg2 b26) (neg2 b27)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b106 : ¬ v 106 := u3x0 (d11765 v h) (neg2 b232) (neg2 b102)
  have b35 : ¬ v 35 := u3x0 (d12674 v h) (neg2 b6) (neg2 b232)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b20 : ¬ v 20 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b80 : v 80 := u5x0 (d12689 v h) b20 b7 b79 (neg2 b232)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b68 : v 68 := u7x0 (d12584 v h) b3 (neg2 b70) (neg2 b78) b67 (neg2 b6) (neg2 b232)
  have b33 : ¬ v 33 := u9x2 (d12511 v h) (neg2 b80) (neg2 b102) b67 b66 (neg2 b6) b35 b74 (neg2 b232)
  have b34 : v 34 := u6x1 (d12579 v h) (neg2 b68) b1 b155 b2 b114
  exact u14x14 (d12586 v h) (neg2 b29) (neg2 b34) (neg2 b68) b153 (neg2 b262) (neg2 b26) (neg2 b58) (neg2 b70) b33 b67 b66 (neg2 b6) b82 (neg2 b232)

theorem d12691 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b35 : ¬ v 35 := u3x0 (d12674 v h) (neg2 b6) (neg2 b232)
  have b107 : v 107 := u3x0 (d12690 v h) (neg2 b6) (neg2 b232)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b79 : ¬ v 79 := u3x0 (d12687 v h) (neg2 b6) (neg2 b232)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b102 : v 102 := u3x0 (d12688 v h) b111 (neg2 b232)
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b78 : v 78 := u7x5 (d12463 v h) b79 (neg2 b6) (neg2 b70) (neg2 b19) (neg2 b5) b77
  have b26 : v 26 := u3x2 h.g22.c3105 (neg2 b102) (neg2 b78)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b155 : ¬ v 155 := u4x0 (d12145 v h) (neg2 b102) (neg2 b6) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b82 : ¬ v 82 := u3x1 h.g31.c3968 (neg2 b232) b35
  have b67 : v 67 := u8x3 (d12509 v h) (neg2 b107) (neg2 b80) (neg2 b102) b66 (neg2 b6) b35 (neg2 b232)
  exact u8x8 (d12618 v h) (neg2 b80) b115 b155 (neg2 b58) (neg2 b67) (neg2 b6) b82 (neg2 b232)

theorem d12692 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x0 (d12687 v h) (neg2 b6) (neg2 b232)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b102 : v 102 := u3x0 (d12688 v h) b111 (neg2 b232)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b80 : ¬ v 80 := u3x0 (d12691 v h) (neg2 b6) (neg2 b232)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b20 : ¬ v 20 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19)
  exact u5x5 (d12689 v h) b80 b20 b7 b79 (neg2 b232)

theorem d12693 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b6 : ¬ v 6 := u2x0 (d12692 v h) (neg2 b232)
  have b106 : v 106 := u3x1 (d12648 v h) b6 (neg2 b232)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b111 : v 111 := u3x1 (d12688 v h) b102 (neg2 b232)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b110 : ¬ v 110 := u2x0 h.g56.c7487 (neg2 b111)
  have b116 : v 116 := u4x1 (d12462 v h) b102 b110 (neg2 b232)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b78 : v 78 := u6x4 (d12443 v h) (neg2 b5) (neg2 b59) (neg2 b74) b80 (neg2 b232)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b13 : ¬ v 13 := u4x1 h.g0.c45 (neg2 b5) (neg2 b19) (neg2 b23)
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b60 : v 60 := u5x0 h.g21.c2995 b77 (neg2 b94) b63 b80
  have b57 : v 57 := u5x0 h.g20.c2806 b61 (neg2 b94) b63 b68
  have b7 : ¬ v 7 := u4x1 h.g2.c182 (neg2 b5) (neg2 b59) (neg2 b60)
  have b17 : ¬ v 17 := u4x2 (d12281 v h) (neg2 b106) (neg2 b57) (neg2 b232)
  have b67 : ¬ v 67 := u3x1 h.g22.c3177 (neg2 b111) b7
  have b66 : ¬ v 66 := u5x2 h.g10.c1017 b7 b9 b13 b80
  exact u5x5 h.g12.c1328 b17 b21 b66 b67 b68

theorem d12694 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b232 : v 232 := Classical.byContradiction (fun z => rejected z)
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b25 : ¬ v 25 := u2x0 (d12395 v h) (neg2 b232)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : v 27 := u2x0 (d12468 v h) (neg2 b232)
  have b5 : v 5 := u2x0 (d12508 v h) (neg2 b232)
  have b19 : v 19 := u2x0 (d12661 v h) (neg2 b232)
  have b6 : ¬ v 6 := u2x0 (d12692 v h) (neg2 b232)
  have b70 : ¬ v 70 := u3x1 h.g31.c3965 (neg2 b232) b6
  have b106 : v 106 := u3x1 (d12648 v h) b6 (neg2 b232)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b111 : v 111 := u3x1 (d12688 v h) b102 (neg2 b232)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b110 : ¬ v 110 := u2x0 h.g56.c7487 (neg2 b111)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b116 : v 116 := u4x1 (d12462 v h) b102 b110 (neg2 b232)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b78 : v 78 := u6x4 (d12443 v h) (neg2 b5) (neg2 b59) (neg2 b74) b80 (neg2 b232)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b23 : ¬ v 23 := u2x0 (d12693 v h) (neg2 b232)
  have b20 : v 20 := u5x0 h.g13.c1451 b77 (neg2 b74) b23 b80
  have b17 : v 17 := u5x0 h.g12.c1343 b21 (neg2 b74) b23 b68
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b57 : ¬ v 57 := u4x1 (d12281 v h) (neg2 b106) (neg2 b17) (neg2 b232)
  have b67 : ¬ v 67 := u3x1 h.g22.c3177 (neg2 b111) b7
  exact u5x5 h.g20.c2800 b57 b61 (neg2 b94) b67 b68

theorem d12698 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 84 ∨ v 202 ∨ v 166 ∨ v 201 ∨ v 165 ∨ v 25 ∨ v 57 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  exact u4x4 (d8022 v h) b168 b204 b25 b57

theorem d12707 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 17 ∨ v 68 ∨ v 66 ∨ v 67 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d12712 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr z))
  exact u2x2 h.g56.c7466 (neg2 b101) (neg2 b102)

theorem d12713 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr z)
  exact u2x2 (d7933 v h) b101 b102

theorem d12714 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 262 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr z))
  exact u2x2 h.g56.c7502 (neg2 b261) (neg2 b262)

theorem d12715 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b261 : ¬ v 261 := fun z => rejected (Or.inr z)
  exact u2x2 (d8055 v h) b261 b262

theorem d12716 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 3 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr z))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u3x3 h.g45.c6439 (neg2 b262) (neg2 b153) b3

theorem d12717 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 261 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u3x3 h.g45.c6440 (neg2 b262) (neg2 b163) b6

theorem d12718 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr z)
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u2x2 h.g45.c6438 (neg2 b262) b158

theorem d12719 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 14 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b180 : v 180 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr z))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u3x3 h.g45.c6444 (neg2 b262) (neg2 b180) b14

theorem d12720 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr z)
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u2x2 h.g22.c3102 (neg2 b102) b70

theorem d12721 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 101 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u3x3 h.g22.c3107 (neg2 b102) (neg2 b86) b42

theorem d12722 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 101 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u3x3 h.g22.c3104 (neg2 b102) (neg2 b74) b18

theorem d12723 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 66 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr z))
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u3x3 h.g22.c3103 (neg2 b102) (neg2 b66) b2

theorem d12724 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b262 : ¬ v 262 := u2x1 (d12714 v h) (neg2 b261)
  exact u2x2 (d7541 v h) (neg2 b267) b262

theorem d12725 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 51 ∨ ¬ v 67 ∨ v 5 ∨ ¬ v 199 ∨ v 196 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b232 : ¬ v 232 := u1x0 (d12694 v h) 
  exact u7x7 (d8615 v h) (neg2 b67) b232 b196 (neg2 b235) b51 (neg2 b199) b5

theorem d12727 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 101 ∨ ¬ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u3x3 h.g22.c3106 (neg2 b102) (neg2 b82) b34

theorem d12728 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 231 ∨ v 233 ∨ v 234 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b232 : ¬ v 232 := u1x0 (d12694 v h) 
  exact u5x5 h.g31.c3987 (neg2 b235) b231 b232 b233 b234

theorem d12729 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 10 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr z))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u3x3 h.g45.c6442 (neg2 b262) (neg2 b172) b10

theorem d12730 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 12 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr z))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u3x3 h.g45.c6443 (neg2 b262) (neg2 b176) b12

theorem d12731 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 16 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr z))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u3x3 h.g45.c6445 (neg2 b262) (neg2 b184) b16

theorem d12732 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 8 ∨ ¬ v 168 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u3x3 h.g45.c6441 (neg2 b262) (neg2 b168) b8

theorem d12733 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b102 : ¬ v 102 := u2x1 (d12712 v h) (neg2 b101)
  exact u2x2 (d7533 v h) (neg2 b107) b102

theorem d12734 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ v 266 ∨ ¬ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b262 : ¬ v 262 := u2x1 (d12714 v h) (neg2 b261)
  exact u3x3 (d7543 v h) (neg2 b271) b262 b266

theorem d12735 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ ¬ v 101 ∨ ¬ v 111 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b102 : ¬ v 102 := u2x1 (d12712 v h) (neg2 b101)
  exact u3x3 (d7535 v h) (neg2 b111) b102 b106

theorem d12736 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 90 ∨ ¬ v 19 ∨ ¬ v 51 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u5x5 (d7766 v h) (neg2 b102) (neg2 b74) (neg2 b90) (neg2 b51) (neg2 b19)

theorem d12737 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 101 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u3x3 h.g22.c3108 (neg2 b102) (neg2 b90) b50

theorem d12738 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 101 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u3x3 h.g22.c3109 (neg2 b102) (neg2 b94) b58

theorem d12740 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 274 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b330 : v 330 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr z))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u3x3 (d8555 v h) (neg2 b330) (neg2 b274) (neg2 b262)

theorem d12742 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 101 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u3x3 h.g22.c3105 (neg2 b102) (neg2 b78) b26

theorem d12744 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 266 ∨ v 261 ∨ ¬ v 18 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : v 306 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u5x5 (d9410 v h) (neg2 b306) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)

theorem d12746 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ ¬ v 101 ∨ v 109 ∨ v 110 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b102 : ¬ v 102 := u2x1 (d12712 v h) (neg2 b101)
  exact u4x4 (d9175 v h) b102 b110 b106 b109

theorem d12747 (v : Nat → Prop) (h : Inputs v) : v 276 ∨ v 274 ∨ v 7 ∨ ¬ v 261 ∨ v 270 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : ¬ v 276 := fun z => rejected (Or.inl z)
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b262 : ¬ v 262 := u2x1 (d12714 v h) (neg2 b261)
  exact u5x5 (d9413 v h) b262 b7 b276 b274 b270

theorem d12749 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 2 ∨ v 68 ∨ ¬ v 17 ∨ ¬ v 35 ∨ v 67 ∨ ¬ v 19 ∨ v 59 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u9x9 (d8745 v h) b2 b67 (neg2 b102) b68 (neg2 b199) (neg2 b17) b59 (neg2 b35) (neg2 b19)

theorem d12750 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 101 ∨ ¬ v 106 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u4x4 (d8755 v h) (neg2 b90) (neg2 b106) (neg2 b102) (neg2 b19)

theorem d12751 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 274 ∨ v 261 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : v 306 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u4x4 (d9369 v h) (neg2 b306) (neg2 b274) (neg2 b262) (neg2 b2)

theorem d12762 (v : Nat → Prop) (h : Inputs v) : v 276 ∨ ¬ v 261 ∨ v 270 ∨ v 7 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : ¬ v 276 := fun z => rejected (Or.inl z)
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b262 : ¬ v 262 := u2x1 (d12714 v h) (neg2 b261)
  exact u5x5 (d9667 v h) b262 b270 b276 b7 b5

theorem d12763 (v : Nat → Prop) (h : Inputs v) : v 276 ∨ v 275 ∨ v 5 ∨ ¬ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : ¬ v 276 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b262 : ¬ v 262 := u2x1 (d12714 v h) (neg2 b261)
  exact u4x4 (d9804 v h) b262 b275 b276 b5

theorem d12766 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 377 ∨ v 349 ∨ v 42 ∨ v 293 ∨ v 376 ∨ v 348 ∨ v 292 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u9x9 (d10215 v h) b42 b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)

theorem d12772 (v : Nat → Prop) (h : Inputs v) : v 307 ∨ v 3 ∨ v 36 ∨ v 189 ∨ v 7 ∨ v 204 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b307 : ¬ v 307 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u7x7 (d10714 v h) b36 b189 b307 b3 b7 b204 (neg2 b262)

theorem d12779 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 261 ∨ ¬ v 168 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u5x5 (d10473 v h) (neg2 b168) (neg2 b266) (neg2 b3) (neg2 b17) (neg2 b262)

theorem d12781 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 76 ∨ ¬ v 101 ∨ v 105 ∨ ¬ v 17 ∨ v 249 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b102 : ¬ v 102 := u2x1 (d12712 v h) (neg2 b101)
  exact u7x7 (d12053 v h) (neg2 b31) b249 (neg2 b17) (neg2 b76) b102 b105 (neg2 b25)

theorem d12800 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 58 ∨ ¬ v 261 ∨ ¬ v 7 ∨ v 298 ∨ v 354 ∨ v 382 ∨ v 8 ∨ v 326 ∨ ¬ v 5 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b262 : ¬ v 262 := u2x1 (d12714 v h) (neg2 b261)
  exact u11x11 (d12200 v h) b262 (neg2 b5) b8 (neg2 b7) b382 b354 b326 b298 b27 b18 (neg2 b58)

theorem d12804 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 71 ∨ v 40 ∨ v 160 ∨ v 124 ∨ v 196 ∨ ¬ v 17 ∨ ¬ v 75 ∨ v 30 ∨ v 6 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b232 : ¬ v 232 := u1x0 (d12694 v h) 
  exact u14x14 (d11738 v h) (neg2 b17) (neg2 b75) b71 b232 b160 b124 b196 b39 b6 b30 b40 b73 (neg2 b25) (neg2 b33)

theorem d12811 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 23 ∨ v 39 ∨ ¬ v 75 ∨ v 27 ∨ v 19 ∨ v 196 ∨ v 198 ∨ v 234 ∨ v 160 ∨ v 162 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b232 : ¬ v 232 := u1x0 (d12694 v h) 
  exact u12x12 (d11438 v h) (neg2 b75) (neg2 b77) b23 b232 b160 b196 b198 b234 b162 b19 b39 b27

theorem d12812 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 23 ∨ v 39 ∨ v 234 ∨ v 198 ∨ v 196 ∨ v 233 ∨ v 161 ∨ v 197 ∨ v 160 ∨ v 162 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b232 : ¬ v 232 := u1x0 (d12694 v h) 
  exact u13x13 (d11435 v h) (neg2 b77) b197 b233 b161 b23 b232 b160 b196 b198 b234 b162 b39 b27

theorem d12826 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 12 ∨ v 261 ∨ v 247 ∨ ¬ v 90 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u6x6 (d10798 v h) b12 b247 (neg2 b90) b11 (neg2 b262) (neg2 b71)

theorem d12827 (v : Nat → Prop) (h : Inputs v) : v 328 ∨ v 12 ∨ ¬ v 261 ∨ v 265 ∨ v 59 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b328 : ¬ v 328 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b262 : ¬ v 262 := u2x1 (d12714 v h) (neg2 b261)
  exact u6x6 (d11924 v h) b262 b328 b59 b265 b12 (neg2 b94)

theorem d12830 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 215 ∨ v 251 ∨ v 143 ∨ v 179 ∨ v 23 ∨ ¬ v 101 ∨ v 249 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inl z))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b102 : ¬ v 102 := u2x1 (d12712 v h) (neg2 b101)
  exact u9x9 (d11673 v h) b102 b215 b179 b251 b143 b23 b14 b249 b105

theorem d12840 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 6 ∨ ¬ v 84 ∨ v 35 ∨ ¬ v 69 ∨ v 197 ∨ v 161 ∨ v 196 ∨ v 160 ∨ v 233 ∨ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b232 : ¬ v 232 := u1x0 (d12694 v h) 
  exact u12x12 (d11467 v h) (neg2 b69) b23 (neg2 b84) b6 b233 b197 b161 b196 b232 b160 b39 b35

theorem d12851 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 233 ∨ v 196 ∨ v 22 ∨ v 197 ∨ v 161 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 160 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b232 : ¬ v 232 := u1x0 (d12694 v h) 
  exact u12x12 (d11489 v h) b5 b233 b197 b161 b196 b160 b198 b234 b162 b22 b232 b38

theorem d12852 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 195 ∨ v 46 ∨ v 43 ∨ v 197 ∨ v 233 ∨ v 231 ∨ v 196 ∨ v 22 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b232 : ¬ v 232 := u1x0 (d12694 v h) 
  exact u11x11 (d11277 v h) (neg2 b88) b46 b196 b233 b197 b232 b22 b231 b195 b43 b38

theorem d12858 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 73 ∨ ¬ v 70 ∨ v 101 ∨ ¬ v 33 ∨ v 30 ∨ ¬ v 25 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u8x8 (d11742 v h) (neg2 b3) (neg2 b102) (neg2 b70) b30 b40 b73 (neg2 b25) (neg2 b33)

theorem d12861 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 101 ∨ ¬ v 74 ∨ ¬ v 114 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b102 : v 102 := u2x0 (d12713 v h) b101
  exact u4x4 (d11248 v h) (neg2 b114) (neg2 b102) (neg2 b74) (neg2 b33)

theorem d12890 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 8 ∨ v 127 ∨ ¬ v 88 ∨ v 20 ∨ ¬ v 261 ∨ v 26 ∨ v 120 ∨ v 118 ∨ ¬ v 58 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b262 : ¬ v 262 := u2x1 (d12714 v h) (neg2 b261)
  exact u11x11 (d12196 v h) b262 (neg2 b88) b127 b20 (neg2 b8) (neg2 b7) b26 b120 b118 (neg2 b58) (neg2 b70)

theorem d12900 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 106 ∨ ¬ v 101 ∨ v 110 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b102 : ¬ v 102 := u2x1 (d12712 v h) (neg2 b101)
  exact u4x4 (d12241 v h) b102 b106 b110 (neg2 b73)

theorem d12902 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 57 ∨ v 8 ∨ ¬ v 261 ∨ ¬ v 5 ∨ ¬ v 58 ∨ v 27 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b262 : ¬ v 262 := u2x1 (d12714 v h) (neg2 b261)
  exact u8x8 (d12262 v h) b262 (neg2 b7) (neg2 b5) b8 (neg2 b20) (neg2 b58) b27 b57

theorem d12907 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 261 ∨ v 80 ∨ v 8 ∨ v 77 ∨ v 78 ∨ v 27 ∨ v 35 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 70 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b262 : v 262 := u2x0 (d12715 v h) b261
  exact u12x12 (d12384 v h) b8 b80 b59 (neg2 b72) b77 b78 b27 b35 (neg2 b5) (neg2 b6) (neg2 b70) (neg2 b262)

theorem d12923 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 17 ∨ ¬ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  exact u3x3 h.g45.c6472 (neg2 b266) (neg2 b153) b17

theorem d12924 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  exact u3x3 (d12716 v h) (neg2 b153) b3 b261

theorem d12925 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 222 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  exact u3x3 h.g30.c3899 (neg2 b222) (neg2 b70) b3

theorem d12927 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b186 : v 186 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  exact u3x3 h.g28.c3667 (neg2 b186) (neg2 b70) b3

theorem d12928 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 114 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  exact u3x3 h.g23.c3203 (neg2 b114) (neg2 b70) b3

theorem d12929 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ ¬ v 265 := by
  apply Classical.byContradiction
  intro rejected
  have b273 : v 273 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : v 265 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b1 : v 1 := u2x1 (d8059 v h) (neg2 b273)
  exact u3x3 (d10041 v h) (neg2 b265) (neg2 b136) (neg2 b1)

theorem d12930 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  exact u3x3 (d12723 v h) b2 (neg2 b66) b101

theorem d12936 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 274 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u3x3 h.g46.c6539 (neg2 b274) (neg2 b158) b2

theorem d12937 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 302 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b302 : v 302 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u3x3 h.g48.c6771 (neg2 b302) (neg2 b158) b2

theorem d12938 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 330 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b330 : v 330 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u3x3 h.g51.c7003 (neg2 b330) (neg2 b158) b2

theorem d12939 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 358 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b358 : v 358 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u3x3 h.g53.c7235 (neg2 b358) (neg2 b158) b2

theorem d12940 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b358 : v 358 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : v 2 := u2x0 (d12939 v h) (neg2 b358)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  exact u3x3 h.g53.c7234 (neg2 b358) (neg2 b153) b1

theorem d12941 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b330 : v 330 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : v 2 := u2x0 (d12938 v h) (neg2 b330)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  exact u3x3 h.g50.c7002 (neg2 b330) (neg2 b153) b1

theorem d12942 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ ¬ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b302 : v 302 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : v 2 := u2x0 (d12937 v h) (neg2 b302)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  exact u3x3 h.g48.c6770 (neg2 b302) (neg2 b153) b1

theorem d12943 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  exact u3x3 h.g46.c6538 (neg2 b274) (neg2 b153) b1

theorem d12945 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 150 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b150 : v 150 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  exact u3x3 h.g25.c3434 (neg2 b150) (neg2 b66) b1

theorem d12946 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 114 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  exact u3x3 h.g23.c3202 (neg2 b114) (neg2 b66) b1

theorem d12947 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 222 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b222 : v 222 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  exact u3x3 h.g30.c3898 (neg2 b222) (neg2 b66) b1

theorem d12948 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 186 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b186 : v 186 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  exact u3x3 h.g28.c3666 (neg2 b186) (neg2 b66) b1

theorem d12963 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 275 ∨ v 243 ∨ v 171 ∨ v 170 ∨ v 242 ∨ v 21 ∨ v 273 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b172 : ¬ v 172 := u4x0 h.g27.c3581 b169 b170 b171
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d12969 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 70 ∨ v 167 ∨ v 239 ∨ v 204 ∨ v 166 ∨ v 238 ∨ v 236 ∨ v 164 ∨ v 132 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  exact u4x4 h.g38.c4853 b132 b168 b204 b240

theorem d12972 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 28 ∨ v 167 ∨ v 239 ∨ v 204 ∨ v 166 ∨ v 238 ∨ v 236 ∨ v 164 ∨ v 132 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  exact u4x4 h.g38.c4853 b132 b168 b204 b240

theorem d12974 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 5 ∨ ¬ v 19 ∨ ¬ v 80 ∨ ¬ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c380 (neg2 b19) (neg2 b22) (neg2 b27)
  have b246 : ¬ v 246 := u3x0 h.g32.c4055 (neg2 b67) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  have b174 : ¬ v 174 := u3x0 h.g27.c3591 (neg2 b67) b11
  exact u6x6 (d12537 v h) (neg2 b80) b210 b174 b246 b30 b11

theorem d12976 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 241 ∨ v 205 ∨ v 169 ∨ ¬ v 80 ∨ v 170 ∨ v 242 ∨ v 206 ∨ v 136 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inl z))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b172 : ¬ v 172 := u4x0 h.g27.c3581 b169 b170 b171
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d12977 (v : Nat → Prop) (h : Inputs v) : v 267 ∨ v 271 ∨ v 269 ∨ v 265 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : ¬ v 267 := fun z => rejected (Or.inl z)
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inl z))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  exact u3x3 h.g45.c6507 (neg2 b270) (neg2 b163) b27

theorem d12982 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 19 ∨ ¬ v 1 ∨ v 198 ∨ v 105 ∨ ¬ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : ¬ v 90 := u4x0 (d12750 v h) b101 (neg2 b106) (neg2 b19)
  exact u2x2 h.g28.c3731 (neg2 b196) b90

theorem d12988 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 114 ∨ v 106 ∨ v 110 ∨ v 116 ∨ v 25 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b35 : ¬ v 35 := u3x1 (d12655 v h) (neg2 b113) (neg2 b5)
  exact u3x3 h.g22.c3131 (neg2 b105) (neg2 b81) b35

theorem d12991 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ ¬ v 105 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b35 : ¬ v 35 := u3x1 (d12655 v h) (neg2 b113) (neg2 b5)
  exact u3x3 h.g22.c3131 (neg2 b105) (neg2 b81) b35

theorem d12992 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 76 ∨ v 206 ∨ v 170 ∨ v 242 ∨ v 134 ∨ v 21 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  exact u10x10 (d12090 v h) (neg2 b76) b242 b170 b206 b134 b169 b205 b241 b133 b21

theorem d12995 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 110 ∨ v 29 ∨ ¬ v 80 ∨ v 112 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u5x3 h.g13.c1576 b25 b29 b66 (neg2 b80)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d13011 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 115 ∨ v 78 ∨ v 110 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  exact u7x7 (d12455 v h) (neg2 b35) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5) b78

theorem d13014 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 25 ∨ ¬ v 115 ∨ ¬ v 6 ∨ ¬ v 70 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  exact u7x7 (d13011 v h) b25 (neg2 b115) b78 b110 (neg2 b6) (neg2 b70) (neg2 b5)

theorem d13048 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 189 ∨ v 225 ∨ ¬ v 36 ∨ ¬ v 8 ∨ v 153 ∨ ¬ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b40 : ¬ v 40 := u4x3 h.g3.c274 (neg2 b8) (neg2 b16) (neg2 b36)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d13052 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 270 ∨ v 314 ∨ v 342 ∨ v 370 ∨ v 271 ∨ ¬ v 204 ∨ v 28 ∨ ¬ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inl z))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b7 : v 7 := u10x9 (d9095 v h) b28 (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240)
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  exact u5x5 h.g11.c1192 b8 b77 b78 b79 b80

theorem d13056 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 194 ∨ v 10 ∨ ¬ v 136 ∨ v 132 ∨ v 27 ∨ ¬ v 1 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b59 : v 59 := u5x4 h.g37.c4795 b27 b132 b43 (neg2 b199)
  have b61 : v 61 := u5x4 h.g40.c5226 b10 (neg2 b136) b45 b194
  exact u4x4 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b59) (neg2 b61)

theorem d13057 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 240 ∨ v 7 ∨ v 27 ∨ ¬ v 34 ∨ ¬ v 1 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b204 : v 204 := u5x3 (d10750 v h) (neg2 b34) b3 b7 (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4912 b7 b153 (neg2 b204) (neg2 b240)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b265 : ¬ v 265 := u2x1 (d12929 v h) (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b267 : v 267 := u5x0 (d12977 v h) b271 b269 b265 b27
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b18 : ¬ v 18 := u4x0 h.g4.c401 (neg2 b20) (neg2 b34) (neg2 b36)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b41 : ¬ v 41 := u8x0 (d13056 v h) b194 b10 (neg2 b136) b132 b27 (neg2 b1) (neg2 b5)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b44 : v 44 := u4x1 (d9242 v h) b41 (neg2 b204) (neg2 b240)
  have b230 : v 230 := u5x4 h.g33.c4140 b3 b122 b41 b194
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b43 : v 43 := u8x1 (d9093 v h) (neg2 b230) b42 b376 b348 b320 b85 (neg2 b199)
  have b45 : v 45 := u5x2 h.g40.c5199 b10 b122 b194 b61
  exact u4x4 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43) (neg2 b45)

theorem d13063 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 28 ∨ ¬ v 168 ∨ v 313 ∨ ¬ v 240 ∨ v 7 ∨ v 27 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  exact u9x9 (d9210 v h) (neg2 b199) b28 (neg2 b168) b369 b341 b313 b27 (neg2 b240) b7

theorem d13078 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 68 ∨ ¬ v 15 ∨ v 67 ∨ v 75 ∨ v 74 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b57 : v 57 := u5x0 h.g20.c2791 b61 b66 b67 b68
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  exact u5x5 h.g21.c2955 b59 b61 b74 b75 b64

theorem d13082 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 281 ∨ v 21 ∨ v 365 ∨ v 367 ∨ v 283 ∨ ¬ v 76 ∨ ¬ v 73 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b244 : ¬ v 244 := u3x1 h.g54.c7320 (neg2 b368) b21
  exact u2x2 h.g47.c6619 (neg2 b284) b244

theorem d13083 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 64 ∨ v 96 ∨ ¬ v 76 ∨ v 74 ∨ ¬ v 57 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b173 : ¬ v 173 := u3x0 h.g27.c3585 (neg2 b73) b22
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b32 : ¬ v 32 := u4x1 h.g7.c595 (neg2 b25) (neg2 b57) (neg2 b64)
  have b77 : ¬ v 77 := u5x1 h.g15.c1727 b27 b30 b75 b32
  have b29 : v 29 := u5x1 h.g15.c1736 b27 b74 b75 b32
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b9 : ¬ v 9 := u4x1 h.g0.c60 (neg2 b1) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b18 : v 18 := u9x0 (d13082 v h) b281 b21 b365 b367 b283 (neg2 b76) (neg2 b73) (neg2 b158)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b210 : ¬ v 210 := u3x0 h.g29.c3829 (neg2 b95) b62
  have b174 : ¬ v 174 := u3x0 h.g27.c3597 (neg2 b95) b62
  have b138 : ¬ v 138 := u3x0 h.g24.c3365 (neg2 b95) b62
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d13084 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 111 ∨ v 148 ∨ v 217 ∨ v 93 ∨ ¬ v 64 ∨ v 96 ∨ ¬ v 71 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : v 8 := u3x2 h.g22.c3178 (neg2 b111) (neg2 b71)
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b60 : v 60 := u3x2 h.g22.c3183 (neg2 b111) (neg2 b95)
  have b16 : ¬ v 16 := u4x1 h.g4.c358 (neg2 b8) (neg2 b60) (neg2 b64)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  exact u8x8 (d11615 v h) (neg2 b71) b184 b254 b218 b148 b217 b16 b253

theorem d13085 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 25 ∨ v 22 ∨ v 93 ∨ ¬ v 64 ∨ v 96 ∨ ¬ v 76 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 68 ∨ ¬ v 71 ∨ ¬ v 57 ∨ v 112 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b217 : ¬ v 217 := u3x0 h.g30.c3867 (neg2 b73) b24
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b8 : v 8 := u3x2 h.g22.c3178 (neg2 b111) (neg2 b71)
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b94 : v 94 := u9x0 (d13084 v h) (neg2 b111) b148 b217 b93 (neg2 b64) b96 (neg2 b71) b2
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b196 : ¬ v 196 := u3x0 h.g28.c3738 (neg2 b94) b59
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b23 : v 23 := u5x3 h.g12.c1407 b18 (neg2 b73) b22 (neg2 b76)
  have b27 : v 27 := u3x2 h.g28.c3743 (neg2 b197) (neg2 b79)
  have b6 : v 6 := u3x2 h.g28.c3741 (neg2 b197) (neg2 b71)
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  exact u5x5 h.g10.c1010 b7 b9 b78 b13 b15

theorem d13086 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 78 ∨ v 148 ∨ v 181 ∨ v 217 ∨ v 253 ∨ ¬ v 64 ∨ ¬ v 76 ∨ ¬ v 17 ∨ ¬ v 71 ∨ v 156 ∨ ¬ v 57 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b181 : ¬ v 181 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b32 : ¬ v 32 := u4x1 h.g7.c601 (neg2 b26) (neg2 b58) (neg2 b64)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b155 : v 155 := u5x2 h.g26.c3490 (neg2 b158) b154 b156 b157
  have b16 : v 16 := u9x7 (d11790 v h) (neg2 b71) b148 b182 b254 b218 b217 b181 b253
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  exact u4x4 h.g4.c349 (neg2 b4) (neg2 b16) (neg2 b58) (neg2 b64)

theorem d13087 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 68 ∨ ¬ v 71 ∨ v 156 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b76 : v 76 := u5x4 h.g21.c2953 b59 b61 b74 b75
  have b96 : ¬ v 96 := u5x4 h.g21.c2954 b59 b61 b74 b75
  have b64 : v 64 := u5x4 h.g21.c2955 b59 b61 b74 b75
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b173 : ¬ v 173 := u3x0 h.g27.c3585 (neg2 b73) b22
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b217 : ¬ v 217 := u3x0 h.g30.c3867 (neg2 b73) b24
  have b181 : ¬ v 181 := u3x0 h.g27.c3635 (neg2 b73) b24
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b25 : ¬ v 25 := u9x0 (d13083 v h) (neg2 b64) b96 (neg2 b76) b74 (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b78 : v 78 := u14x0 (d13085 v h) b25 b22 b93 (neg2 b64) b96 (neg2 b76) (neg2 b73) (neg2 b5) b68 (neg2 b71) (neg2 b57) b112 (neg2 b1)
  have b58 : ¬ v 58 := u13x0 (d13086 v h) (neg2 b78) b148 b181 b217 b253 (neg2 b64) (neg2 b76) (neg2 b17) (neg2 b71) b156 (neg2 b57) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b174 : ¬ v 174 := u3x0 h.g27.c3597 (neg2 b95) b62
  have b138 : ¬ v 138 := u3x0 h.g24.c3365 (neg2 b95) b62
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b6 : v 6 := u3x2 h.g28.c3733 (neg2 b196) (neg2 b70)
  have b12 : v 12 := u8x7 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d13088 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 139 ∨ v 175 ∨ v 211 ∨ v 58 ∨ ¬ v 73 ∨ v 247 ∨ v 356 ∨ ¬ v 71 ∨ v 62 ∨ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inl z))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b173 : ¬ v 173 := u3x0 h.g27.c3585 (neg2 b73) b22
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b174 : ¬ v 174 := u3x0 h.g27.c3597 (neg2 b95) b62
  have b138 : ¬ v 138 := u3x0 h.g24.c3365 (neg2 b95) b62
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b72 : v 72 := u5x4 h.g21.c2893 b58 b61 b62 (neg2 b95)
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b12 : v 12 := u8x7 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  exact u4x4 h.g25.c3399 (neg2 b144) b141 b142 b143

theorem d13089 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 64 ∨ v 96 ∨ ¬ v 76 ∨ v 300 ∨ v 356 ∨ ¬ v 74 ∨ v 68 ∨ ¬ v 71 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b16 : v 16 := u9x7 (d11790 v h) (neg2 b71) b148 b182 b254 b218 b217 b181 b253
  have b3 : ¬ v 3 := u4x0 h.g4.c343 (neg2 b16) (neg2 b57) (neg2 b64)
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b95 : ¬ v 95 := u13x0 (d13088 v h) b139 b175 b211 b58 (neg2 b73) b247 b356 (neg2 b71) b62 b61 (neg2 b11) (neg2 b1)
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b140 : ¬ v 140 := u3x1 h.g48.c6741 (neg2 b298) b62
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d13090 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 136 ∨ v 254 ∨ ¬ v 6 ∨ ¬ v 64 ∨ ¬ v 76 ∨ v 59 ∨ ¬ v 74 ∨ v 68 ∨ ¬ v 71 ∨ ¬ v 57 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b24 : ¬ v 24 := u4x1 h.g5.c483 (neg2 b17) (neg2 b57) (neg2 b64)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b135 : ¬ v 135 := u3x0 h.g24.c3344 (neg2 b76) b21
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b16 : v 16 := u9x7 (d11790 v h) (neg2 b71) b148 b182 b254 b218 b217 b181 b253
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b3 : ¬ v 3 := u4x0 h.g4.c343 (neg2 b16) (neg2 b57) (neg2 b64)
  have b83 : v 83 := u2x1 h.g24.c3333 (neg2 b134)
  have b10 : v 10 := u3x2 h.g24.c3335 (neg2 b134) (neg2 b71)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b33 : v 33 := u7x5 (d8760 v h) b68 b66 b67 b3 (neg2 b6) (neg2 b35)
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  exact u5x5 h.g16.c1920 b34 b37 b38 (neg2 b83) b40

theorem d13091 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 17 ∨ ¬ v 9 ∨ v 254 ∨ ¬ v 64 ∨ ¬ v 74 ∨ v 68 ∨ ¬ v 71 ∨ ¬ v 57 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b16 : v 16 := u9x7 (d11790 v h) (neg2 b71) b148 b182 b254 b218 b217 b181 b253
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b3 : ¬ v 3 := u4x0 h.g4.c343 (neg2 b16) (neg2 b57) (neg2 b64)
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b41 : v 41 := u6x1 (d11220 v h) (neg2 b71) b4 b122 b3 b12
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g41.c5524 b12 b122 b46 b194 b62

theorem d13093 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 254 ∨ v 253 ∨ v 217 ∨ v 148 ∨ ¬ v 71 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  exact u8x8 (d11615 v h) (neg2 b71) b184 b254 b218 b148 b217 b16 b253

theorem d13094 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 5 ∨ ¬ v 113 ∨ v 17 ∨ ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 74 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : ¬ v 19 := u4x2 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b24)
  have b21 : ¬ v 21 := u4x2 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b24)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b67 : v 67 := u5x3 h.g12.c1329 b17 b21 b66 (neg2 b76)
  have b197 : v 197 := u4x1 (d12396 v h) (neg2 b113) b196 b198
  exact u3x3 h.g28.c3740 (neg2 b197) (neg2 b67) b5

theorem d13095 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 265 ∨ v 59 ∨ ¬ v 74 ∨ v 68 ∨ ¬ v 71 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b73 : ¬ v 73 := u13x0 (d13089 v h) (neg2 b64) b96 (neg2 b76) b300 b356 (neg2 b74) b68 (neg2 b71) (neg2 b57) b61 (neg2 b11) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b16 : v 16 := u7x0 (d13093 v h) b254 b253 b217 b148 (neg2 b71) b2
  have b3 : ¬ v 3 := u4x0 h.g4.c343 (neg2 b16) (neg2 b57) (neg2 b64)
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b113 : v 113 := u5x4 (d10984 v h) b17 (neg2 b74) b115 (neg2 b76)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b25 : ¬ v 25 := u4x3 (d11564 v h) (neg2 b57) b73 (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b40 : ¬ v 40 := u4x1 h.g8.c679 (neg2 b33) (neg2 b57) (neg2 b64)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b35 : v 35 := u5x0 h.g16.c1944 b73 b38 b75 b40
  have b5 : ¬ v 5 := u3x2 (d12655 v h) (neg2 b113) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b24 : ¬ v 24 := u10x0 (d13094 v h) b5 (neg2 b113) b17 (neg2 b10) (neg2 b16) (neg2 b6) (neg2 b76) (neg2 b74) b66
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b9 : ¬ v 9 := u11x2 (d13091 v h) b24 b17 b254 (neg2 b64) (neg2 b74) b68 (neg2 b71) (neg2 b57) (neg2 b11) (neg2 b1)
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b189 : v 189 := u5x3 h.g39.c5154 b9 b37 b153 b61
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b27 : ¬ v 27 := u4x2 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b29)
  exact u5x5 (d12977 v h) b267 b271 b269 b265 b27

theorem d13096 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ ¬ v 74 ∨ v 68 ∨ ¬ v 71 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b73 : ¬ v 73 := u13x0 (d13089 v h) (neg2 b64) b96 (neg2 b76) b300 b356 (neg2 b74) b68 (neg2 b71) (neg2 b57) b61 (neg2 b11) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b16 : v 16 := u7x0 (d13093 v h) b254 b253 b217 b148 (neg2 b71) b2
  have b3 : ¬ v 3 := u4x0 h.g4.c343 (neg2 b16) (neg2 b57) (neg2 b64)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u11x0 (d13095 v h) b265 b59 (neg2 b74) b68 (neg2 b71) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b136 : ¬ v 136 := u13x1 (d13090 v h) (neg2 b17) b254 (neg2 b6) (neg2 b64) (neg2 b76) b59 (neg2 b74) b68 (neg2 b71) (neg2 b57) (neg2 b11) (neg2 b1)
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b72 : v 72 := u5x4 h.g21.c2893 b58 b61 b62 (neg2 b95)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b40 : ¬ v 40 := u4x1 h.g8.c679 (neg2 b33) (neg2 b57) (neg2 b64)
  have b39 : ¬ v 39 := u7x0 (d11565 v h) (neg2 b74) (neg2 b17) b251 (neg2 b1) (neg2 b76) (neg2 b33)
  exact u5x5 h.g15.c1869 b34 b69 b38 b39 b40

theorem d13097 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 74 ∨ v 68 ∨ ¬ v 71 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b58 : v 58 := u10x0 (d13096 v h) b59 (neg2 b74) b68 (neg2 b71) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  exact u11x11 (d13095 v h) b17 b265 b59 (neg2 b74) b68 (neg2 b71) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)

theorem d13098 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 19 ∨ v 17 ∨ ¬ v 10 ∨ v 115 ∨ ¬ v 6 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 68 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b113 : v 113 := u5x4 (d10984 v h) b17 (neg2 b74) b115 (neg2 b76)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b197 : v 197 := u4x1 (d12396 v h) (neg2 b113) b196 b198
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b67 : ¬ v 67 := u3x1 h.g28.c3740 (neg2 b197) b5
  have b25 : ¬ v 25 := u4x3 (d11564 v h) (neg2 b57) b73 (neg2 b33)
  have b35 : ¬ v 35 := u4x1 h.g8.c674 (neg2 b33) (neg2 b57) (neg2 b59)
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b27 : ¬ v 27 := u4x2 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b29)
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d13099 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 76 ∨ v 73 ∨ ¬ v 57 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  exact u7x7 (d11394 v h) b75 b62 (neg2 b57) b38 b76 b73 (neg2 b33)

theorem d13100 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 17 ∨ ¬ v 10 ∨ v 115 ∨ ¬ v 6 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 68 ∨ v 156 ∨ ¬ v 57 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b19 : ¬ v 19 := u4x1 h.g5.c484 (neg2 b18) (neg2 b58) (neg2 b59)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u11x0 (d13098 v h) b19 b17 (neg2 b10) b115 (neg2 b6) (neg2 b59) (neg2 b74) b68 (neg2 b57) (neg2 b1)
  have b33 : ¬ v 33 := u7x0 (d13099 v h) b76 b73 (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g18.c2268 b43 b73 b46 b75 (neg2 b88)

theorem d13101 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 58 ∨ v 73 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 68 ∨ ¬ v 71 ∨ v 62 ∨ ¬ v 57 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b63 : v 63 := u5x3 h.g20.c2842 b58 b69 b62 b72
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b39 : v 39 := u6x5 (d11343 v h) (neg2 b84) b250 b214 b178 b13
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b35 : ¬ v 35 := u4x0 h.g8.c689 (neg2 b39) (neg2 b59) (neg2 b63)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b38 : v 38 := u5x2 h.g16.c1943 b35 b73 b75 (neg2 b84)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b12 : v 12 := u5x4 (d11164 v h) (neg2 b225) b334 (neg2 b71) b3
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b37 : ¬ v 37 := u4x2 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b38)
  have b67 : ¬ v 67 := u3x1 h.g28.c3740 (neg2 b197) b5
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d13102 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 68 ∨ ¬ v 71 ∨ v 156 ∨ ¬ v 57 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b58 : ¬ v 58 := u13x0 (d13100 v h) b17 (neg2 b10) b115 (neg2 b6) (neg2 b59) (neg2 b74) b68 b156 (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b33 : v 33 := u11x0 (d13101 v h) b58 b73 (neg2 b59) (neg2 b74) b68 (neg2 b71) b62 (neg2 b57) b75 (neg2 b1)
  have b35 : ¬ v 35 := u4x1 h.g8.c674 (neg2 b33) (neg2 b57) (neg2 b59)
  have b76 : v 76 := u7x1 (d13099 v h) (neg2 b33) b73 (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  exact u11x11 (d13098 v h) (neg2 b76) b19 b17 (neg2 b10) b115 (neg2 b6) (neg2 b59) (neg2 b74) b68 (neg2 b57) (neg2 b1)

theorem d13103 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 67 ∨ ¬ v 17 ∨ ¬ v 10 ∨ v 3 ∨ ¬ v 59 ∨ ¬ v 18 ∨ v 68 ∨ ¬ v 57 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b35 : ¬ v 35 := u4x1 h.g8.c674 (neg2 b33) (neg2 b57) (neg2 b59)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b50 : v 50 := u5x3 h.g34.c4428 b2 b34 b153 b58
  have b194 : ¬ v 194 := u5x3 h.g34.c4425 b2 b34 b153 b58
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b41 : v 41 := u4x3 (d7988 v h) (neg2 b225) b3 (neg2 b189)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b54 : v 54 := u5x3 h.g42.c5611 b22 b127 b46 b62
  exact u4x4 h.g4.c331 (neg2 b10) (neg2 b12) (neg2 b53) (neg2 b54)

theorem d13104 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 17 ∨ ¬ v 10 ∨ v 115 ∨ v 3 ∨ ¬ v 59 ∨ ¬ v 74 ∨ v 68 ∨ ¬ v 57 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b19 : ¬ v 19 := u4x1 h.g5.c478 (neg2 b17) (neg2 b57) (neg2 b59)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b67 : ¬ v 67 := u3x1 h.g28.c3740 (neg2 b197) b5
  have b33 : ¬ v 33 := u11x0 (d13103 v h) b67 (neg2 b17) (neg2 b10) b3 (neg2 b59) (neg2 b18) b68 (neg2 b57) (neg2 b11) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b63 : v 63 := u8x3 (d11542 v h) b115 (neg2 b74) b3 b62 b113 (neg2 b57) (neg2 b76)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b23 : ¬ v 23 := u4x1 h.g5.c482 (neg2 b17) (neg2 b57) (neg2 b63)
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  exact u6x6 (d11585 v h) (neg2 b74) b13 b215 b179 b251 b23

theorem d13105 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 17 ∨ ¬ v 59 ∨ ¬ v 74 ∨ ¬ v 71 ∨ v 62 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b63 : v 63 := u5x3 h.g20.c2842 b58 b69 b62 b72
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b23 : ¬ v 23 := u4x1 h.g5.c482 (neg2 b17) (neg2 b57) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b39 : v 39 := u6x5 (d11343 v h) (neg2 b84) b250 b214 b178 b13
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b35 : ¬ v 35 := u4x0 h.g8.c689 (neg2 b39) (neg2 b59) (neg2 b63)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b235 : ¬ v 235 := u5x4 h.g36.c4668 b5 b35 b153 (neg2 b199)
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b163 : ¬ v 163 := u7x6 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b225)
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b216 : ¬ v 216 := u5x3 h.g43.c5913 b23 b127 b163 b235
  exact u2x2 h.g51.c7042 (neg2 b335) b216

theorem d13106 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 71 ∨ v 156 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b74 : v 74 := u9x0 (d13087 v h) b68 (neg2 b71) b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b59 : v 59 := u9x0 (d13097 v h) (neg2 b74) b68 (neg2 b71) (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b10 : v 10 := u5x1 h.g10.c1087 b3 b66 (neg2 b71) b68
  have b17 : v 17 := u10x0 (d13102 v h) (neg2 b59) (neg2 b74) b68 (neg2 b71) b156 (neg2 b57) (neg2 b11) b75 (neg2 b1)
  have b19 : ¬ v 19 := u4x1 h.g5.c478 (neg2 b17) (neg2 b57) (neg2 b59)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b76 : ¬ v 76 := u11x0 (d13104 v h) (neg2 b17) (neg2 b10) b115 b3 (neg2 b59) (neg2 b74) b68 (neg2 b57) (neg2 b11) (neg2 b1)
  have b33 : v 33 := u8x0 (d13105 v h) (neg2 b17) (neg2 b59) (neg2 b74) (neg2 b71) b62 (neg2 b57) (neg2 b1)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b35 : ¬ v 35 := u4x1 h.g8.c674 (neg2 b33) (neg2 b57) (neg2 b59)
  have b67 : v 67 := u11x1 (d13103 v h) (neg2 b33) (neg2 b17) (neg2 b10) b3 (neg2 b59) (neg2 b18) b68 (neg2 b57) (neg2 b11) (neg2 b1)
  have b81 : ¬ v 81 := u5x1 h.g16.c1969 b35 b38 b75 b76
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d13107 (v : Nat → Prop) (h : Inputs v) : v 105 ∨ ¬ v 42 ∨ ¬ v 4 ∨ ¬ v 86 ∨ ¬ v 71 ∨ v 107 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : ¬ v 105 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  exact u4x4 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42) (neg2 b43)

theorem d13109 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 217 ∨ v 148 ∨ v 253 ∨ ¬ v 64 ∨ ¬ v 42 ∨ ¬ v 4 ∨ ¬ v 86 ∨ ¬ v 71 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b48 : ¬ v 48 := u4x1 h.g8.c741 (neg2 b42) (neg2 b58) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b254 : ¬ v 254 := u3x0 h.g33.c4110 (neg2 b86) b48
  have b218 : ¬ v 218 := u3x0 h.g30.c3878 (neg2 b86) b48
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  exact u8x8 (d11615 v h) (neg2 b71) b184 b254 b218 b148 b217 b16 b253

theorem d13110 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 156 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b68 : v 68 := u8x0 (d13106 v h) (neg2 b71) b156 (neg2 b57) b61 (neg2 b11) b75 (neg2 b1)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b105 : v 105 := u7x0 (d13107 v h) (neg2 b42) (neg2 b4) (neg2 b86) (neg2 b71) b107 (neg2 b70)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b76 : v 76 := u5x4 h.g21.c2971 b59 b61 b62 b75
  have b96 : ¬ v 96 := u5x4 h.g21.c2972 b59 b61 b62 b75
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b58 : ¬ v 58 := u10x0 (d13109 v h) b217 b148 b253 (neg2 b64) (neg2 b42) (neg2 b4) (neg2 b86) (neg2 b71) b261
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  exact u13x13 (d13088 v h) (neg2 b95) b139 b175 b211 b58 (neg2 b73) b247 b356 (neg2 b71) b62 b61 (neg2 b11) (neg2 b1)

theorem d13111 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 18 ∨ v 22 ∨ ¬ v 73 ∨ v 355 ∨ ¬ v 76 ∨ v 356 ∨ ¬ v 57 ∨ v 112 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b144 : v 144 := u2x1 h.g53.c7200 (neg2 b354)
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b141 : ¬ v 141 := u3x0 h.g25.c3378 (neg2 b73) b23
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b20 : v 20 := u5x0 h.g13.c1488 (neg2 b73) b22 b23 (neg2 b76)
  have b142 : v 142 := u4x2 h.g25.c3399 (neg2 b144) b141 b143
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b82 : v 82 := u2x1 h.g25.c3383 (neg2 b142)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b111 : ¬ v 111 := u3x0 h.g22.c3183 (neg2 b95) b60
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  exact u3x3 h.g22.c3172 (neg2 b110) (neg2 b82) b36

theorem d13112 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 58 ∨ v 357 ∨ v 253 ∨ v 96 ∨ ¬ v 76 ∨ v 59 ∨ v 71 ∨ v 156 ∨ ¬ v 57 ∨ ¬ v 11 ∨ v 107 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b357 : ¬ v 357 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b173 : ¬ v 173 := u3x0 h.g27.c3585 (neg2 b73) b22
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b18 : v 18 := u5x0 h.g12.c1401 (neg2 b73) b22 b71 (neg2 b76)
  have b95 : ¬ v 95 := u10x0 (d13111 v h) (neg2 b18) b22 (neg2 b73) b355 (neg2 b76) b356 (neg2 b57) b112 (neg2 b1)
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b105 : ¬ v 105 := u3x0 h.g22.c3134 (neg2 b93) b59
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b360 : ¬ v 360 := u2x0 h.g53.c7249 b256
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b140 : ¬ v 140 := u3x1 h.g48.c6741 (neg2 b298) b62
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b135 : ¬ v 135 := u3x0 h.g24.c3344 (neg2 b76) b21
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b83 : v 83 := u2x1 h.g24.c3333 (neg2 b134)
  have b38 : v 38 := u9x0 (d11792 v h) b211 b175 b312 (neg2 b83) b309 b173 b209 (neg2 b74)
  have b33 : ¬ v 33 := u4x2 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b38)
  have b37 : ¬ v 37 := u4x2 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b38)
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b194 : ¬ v 194 := u3x1 h.g53.c7243 (neg2 b359) b2
  have b5 : v 5 := u3x2 h.g53.c7244 (neg2 b359) (neg2 b199)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b41 : v 41 := u5x2 h.g33.c4194 b3 b33 b194 b230
  exact u7x7 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)

end Cached8101.EightSquare
