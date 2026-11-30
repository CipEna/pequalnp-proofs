import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup32

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d18016 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 69 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 34 ∨ v 228 ∨ v 192 ∨ v 120 ∨ ¬ v 70 ∨ v 74 ∨ v 193 ∨ v 121 ∨ v 229 ∨ ¬ v 41 ∨ v 118 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b8 : v 8 := u11x3 (d17909 v h) (neg2 b69) (neg2 b25) b27 b43 (neg2 b41) (neg2 b70) b74 b79 b73 (neg2 b3)
  have b4 : v 4 := u12x0 (d18015 v h) b43 (neg2 b69) b228 b192 b120 (neg2 b70) b193 b121 b229 b118 b6
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d18017 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 69 ∨ v 35 ∨ v 156 ∨ v 228 ∨ v 192 ∨ ¬ v 70 ∨ v 193 ∨ v 157 ∨ v 229 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b158 : v 158 := u5x2 h.g37.c4745 b6 b35 b194 b230
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d18018 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 34 ∨ ¬ v 70 ∨ v 189 ∨ v 6 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b14 : ¬ v 14 := u6x0 (d16665 v h) (neg2 b2) (neg2 b4) b153 b189 (neg2 b34)
  have b16 : v 16 := u5x4 h.g10.c1128 b6 b73 (neg2 b70) b14
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d18019 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 27 ∨ ¬ v 77 ∨ ¬ v 199 ∨ v 196 ∨ ¬ v 75 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  exact u6x6 (d17228 v h) (neg2 b77) b27 b196 (neg2 b199) b198 b197

theorem d18020 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 5 ∨ ¬ v 21 ∨ v 153 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b11 : ¬ v 11 := u6x2 (d16879 v h) (neg2 b22) (neg2 b21) b189 b153 (neg2 b19)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37) (neg2 b38)

theorem d18021 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 23 ∨ ¬ v 50 ∨ ¬ v 43 ∨ v 19 ∨ ¬ v 199 ∨ ¬ v 22 ∨ v 69 ∨ v 196 ∨ v 71 ∨ v 101 ∨ v 74 ∨ ¬ v 76 ∨ ¬ v 41 ∨ v 111 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b27 : ¬ v 27 := u4x1 h.g6.c534 (neg2 b25) (neg2 b41) (neg2 b43)
  have b77 : ¬ v 77 := u7x2 (d18019 v h) b19 b27 (neg2 b199) b196 (neg2 b75) (neg2 b76)
  have b26 : ¬ v 26 := u4x1 h.g6.c561 (neg2 b25) (neg2 b49) (neg2 b50)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  exact u4x4 h.g4.c390 (neg2 b22) (neg2 b23) (neg2 b30) (neg2 b31)

theorem d18022 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 80 ∨ v 25 ∨ ¬ v 23 ∨ ¬ v 22 ∨ ¬ v 21 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : ¬ v 29 := u4x2 h.g4.c387 (neg2 b21) (neg2 b22) (neg2 b30)
  have b31 : ¬ v 31 := u4x3 h.g4.c390 (neg2 b22) (neg2 b23) (neg2 b30)
  exact u5x5 h.g13.c1579 b25 b29 b66 b31 (neg2 b80)

theorem d18023 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : v 76 := u7x0 (d17971 v h) (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b74 : ¬ v 74 := u7x0 (d18000 v h) (neg2 b41) b33 b189 b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b2 : v 2 := u6x0 (d18009 v h) b156 b101 b157 (neg2 b41) (neg2 b3)
  have b35 : ¬ v 35 := u14x0 (d18010 v h) (neg2 b2) (neg2 b21) b153 (neg2 b34) b71 (neg2 b75) b106 (neg2 b76) b81 b189 b6 (neg2 b3) b18
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b4 : ¬ v 4 := u8x0 (d18018 v h) (neg2 b2) b153 (neg2 b34) (neg2 b70) b189 b6 b73
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b69 : ¬ v 69 := u11x1 (d18017 v h) b4 b35 b156 b228 b192 (neg2 b70) b193 b157 b229 b6
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b19 : ¬ v 19 := u6x0 (d18020 v h) (neg2 b22) (neg2 b5) (neg2 b21) b153 b189
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b43 : v 43 := u7x4 (d17907 v h) b19 (neg2 b199) (neg2 b85) b196 (neg2 b75) (neg2 b76)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b252 : v 252 := u5x0 (d17020 v h) b337 b338 b339 (neg2 b75)
  have b50 : v 50 := u3x2 h.g25.c3464 (neg2 b154) (neg2 b89)
  have b23 : v 23 := u6x1 (d17070 v h) (neg2 b252) b367 b365 (neg2 b76) b366
  have b25 : ¬ v 25 := u16x0 (d18021 v h) (neg2 b23) (neg2 b50) (neg2 b43) b19 (neg2 b199) (neg2 b22) b69 b196 b71 b101 b74 (neg2 b76) (neg2 b41) b111 b73
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b30 : ¬ v 30 := u7x0 (d18022 v h) (neg2 b80) b25 (neg2 b23) (neg2 b22) (neg2 b21) b66
  have b26 : v 26 := u5x0 h.g14.c1618 b69 b30 b71 (neg2 b80)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d18024 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 66 ∨ v 67 ∨ ¬ v 83 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d18025 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 153 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 35 ∨ v 76 ∨ v 41 ∨ v 33 ∨ v 189 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b5 : ¬ v 5 := u8x3 (d17795 v h) b153 b67 (neg2 b35) (neg2 b78) b25 (neg2 b27) b189
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b68 : v 68 := u8x0 (d18024 v h) b66 b67 (neg2 b83) b25 (neg2 b27) (neg2 b35) b33
  have b43 : v 43 := u9x0 (d17804 v h) (neg2 b68) (neg2 b115) b5 b41 b75 (neg2 b106) b76 b17
  have b29 : ¬ v 29 := u8x0 (d17807 v h) (neg2 b43) (neg2 b35) (neg2 b115) b66 b41 (neg2 b27) b33
  have b32 : v 32 := u5x4 h.g13.c1574 b25 b29 b66 b67
  have b40 : ¬ v 40 := u4x3 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35)
  have b48 : ¬ v 48 := u4x3 h.g6.c550 (neg2 b27) (neg2 b32) (neg2 b43)
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b45 : v 45 := u5x1 h.g17.c2143 b41 b66 b67 b48
  exact u4x4 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43) (neg2 b45)

theorem d18026 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 66 ∨ ¬ v 116 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d18028 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 43 ∨ v 161 ∨ v 66 ∨ ¬ v 21 ∨ ¬ v 116 ∨ ¬ v 20 ∨ ¬ v 69 ∨ ¬ v 74 ∨ v 41 ∨ v 6 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b45 : ¬ v 45 := u4x3 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b44)
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b87 : ¬ v 87 := u5x3 h.g17.c2144 b41 b45 b66 b68
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  exact u10x10 (d17756 v h) b88 b161 b156 b160 b6 (neg2 b74) b154 (neg2 b69) b17 b18

theorem d18029 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 21 ∨ v 153 ∨ v 25 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 35 ∨ v 76 ∨ v 41 ∨ v 33 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b115 : ¬ v 115 := u12x0 (d18025 v h) b153 (neg2 b78) b25 (neg2 b27) b75 (neg2 b35) b76 b41 b33 b189 b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b67 : v 67 := u7x0 (d18026 v h) b66 (neg2 b116) b25 (neg2 b27) (neg2 b35) b33
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b43 : v 43 := u9x0 (d17810 v h) (neg2 b67) (neg2 b116) b5 b41 b75 (neg2 b106) b76 b17
  have b44 : ¬ v 44 := u13x0 (d18028 v h) (neg2 b43) b161 b66 (neg2 b21) (neg2 b116) (neg2 b20) (neg2 b69) (neg2 b74) b41 b6 b17 b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  have b46 : v 46 := u5x2 h.g18.c2348 b44 b77 b79 b80
  have b36 : v 36 := u7x3 (d17844 v h) b80 b44 (neg2 b43) (neg2 b35) b77 b79
  have b87 : v 87 := u4x1 (d11926 v h) b41 b86 (neg2 b116)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  exact u4x4 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45) (neg2 b46)

theorem d18030 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 68 ∨ v 153 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 35 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b29 : ¬ v 29 := u6x0 (d17710 v h) (neg2 b35) (neg2 b5) (neg2 b27) b153 b189
  have b31 : v 31 := u5x3 h.g14.c1587 b25 b29 (neg2 b78) b68
  have b39 : ¬ v 39 := u4x3 h.g6.c521 (neg2 b27) (neg2 b31) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d18031 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 4 ∨ ¬ v 67 ∨ v 21 ∨ v 5 ∨ v 88 ∨ ¬ v 69 ∨ ¬ v 74 ∨ v 85 ∨ v 6 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b156 : v 156 := u10x2 (d17756 v h) b88 b161 b160 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b72 : v 72 := u5x4 h.g12.c1418 b18 b21 (neg2 b74) b71
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  exact u5x5 (d13177 v h) b5 b196 (neg2 b67) b198 (neg2 b199)

theorem d18032 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 25 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 35 ∨ v 76 ∨ v 41 ∨ v 33 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b115 : ¬ v 115 := u12x0 (d18025 v h) b153 (neg2 b78) b25 (neg2 b27) b75 (neg2 b35) b76 b41 b33 b189 b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b5 : ¬ v 5 := u8x0 (d18030 v h) b68 b153 (neg2 b78) b25 (neg2 b27) (neg2 b35) b189
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b21 : ¬ v 21 := u15x1 (d18029 v h) b5 b153 b25 (neg2 b27) b75 (neg2 b35) b76 b41 b33 b189 b6 b79 b17 b18
  have b67 : v 67 := u7x0 (d18026 v h) b66 (neg2 b116) b25 (neg2 b27) (neg2 b35) b33
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b43 : v 43 := u9x0 (d17810 v h) (neg2 b67) (neg2 b116) b5 b41 b75 (neg2 b106) b76 b17
  have b19 : v 19 := u12x0 (d18031 v h) b4 (neg2 b67) b21 b5 b88 (neg2 b69) (neg2 b74) b85 b6 b17 b18
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b44 : ¬ v 44 := u4x3 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b43)
  exact u7x7 (d17844 v h) b80 b44 (neg2 b43) b36 (neg2 b35) b77 b79

theorem d18033 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 163 ∨ ¬ v 267 ∨ v 342 ∨ v 314 ∨ v 370 ∨ v 270 ∨ v 338 ∨ v 366 ∨ v 310 ∨ v 274 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 12 ∨ v 75 ∨ v 76 ∨ v 41 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b22 : v 22 := u5x0 h.g42.c5591 b127 b163 b54 b235
  have b8 : ¬ v 8 := u4x0 h.g2.c216 (neg2 b12) (neg2 b20) (neg2 b22)
  have b7 : ¬ v 7 := u4x0 h.g0.c48 (neg2 b11) (neg2 b20) (neg2 b22)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b30 : v 30 := u5x0 h.g42.c5672 b132 b168 b54 b240
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b19 : ¬ v 19 := u4x0 h.g4.c380 (neg2 b22) (neg2 b27) (neg2 b30)
  have b28 : ¬ v 28 := u4x2 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b30)
  have b343 : ¬ v 343 := u4x0 (d14764 v h) (neg2 b271) (neg2 b20) (neg2 b267)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b29 : v 29 := u10x7 (d9885 v h) b25 b342 b314 b370 b315 b343 b371 (neg2 b244) b7
  have b21 : v 21 := u12x0 (d9773 v h) (neg2 b244) b311 b367 b339 b365 b309 b337 b310 b338 b366 b5
  exact u4x4 h.g4.c387 (neg2 b21) (neg2 b22) (neg2 b29) (neg2 b30)

theorem d18034 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 75 ∨ ¬ v 35 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b41 : ¬ v 41 := u6x0 (d18023 v h) b33 b189 b17 (neg2 b3) b18
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b27 : v 27 := u9x0 (d17927 v h) (neg2 b12) b75 b112 (neg2 b106) b76 b111 b73 (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b25 : ¬ v 25 := u8x2 (d17778 v h) (neg2 b27) b75 b6 b76 (neg2 b69) b17 (neg2 b3)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b153 : v 153 := u13x0 (d18032 v h) b25 (neg2 b27) b75 (neg2 b35) b76 b41 b33 b189 b6 b79 b17 b18
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b370 : ¬ v 370 := u3x0 h.g54.c7333 (neg2 b153) b25
  have b314 : ¬ v 314 := u3x0 h.g49.c6869 (neg2 b153) b25
  have b342 : ¬ v 342 := u3x0 h.g52.c7101 (neg2 b153) b25
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b5 : v 5 := u20x0 (d18033 v h) b163 (neg2 b267) b342 b314 b370 b270 b338 b366 b310 b274 (neg2 b20) b25 (neg2 b27) (neg2 b12) b75 b76 b41 b17 (neg2 b3)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b157 : v 157 := u6x2 (d16890 v h) (neg2 b74) b18 b156 (neg2 b158) b154
  have b68 : ¬ v 68 := u2x0 (d16341 v h) (neg2 b152)
  have b80 : ¬ v 80 := u3x1 h.g25.c3453 (neg2 b152) b25
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b72 : v 72 := u5x4 h.g16.c1900 b34 b37 b70 (neg2 b83)
  have b45 : v 45 := u5x2 h.g40.c5170 b9 b37 b189 b225
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b43 : ¬ v 43 := u4x2 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b45)
  have b58 : ¬ v 58 := u7x0 (d15918 v h) (neg2 b4) (neg2 b12) b77 (neg2 b2) b79 b80
  exact u14x14 (d17734 v h) b43 b58 b34 (neg2 b5) b75 b162 b41 b161 b76 b6 (neg2 b101) b17 (neg2 b3) b18

theorem d18035 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 35 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u6x0 (d18023 v h) b33 b189 b17 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b27 : v 27 := u9x0 (d17927 v h) (neg2 b12) b75 b112 (neg2 b106) b76 b111 b73 (neg2 b3)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b25 : ¬ v 25 := u8x2 (d17778 v h) (neg2 b27) b75 b6 b76 (neg2 b69) b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b153 : v 153 := u13x0 (d18032 v h) b25 (neg2 b27) b75 (neg2 b35) b76 b41 b33 b189 b6 b79 b17 b18
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b370 : ¬ v 370 := u3x0 h.g54.c7333 (neg2 b153) b25
  have b314 : ¬ v 314 := u3x0 h.g49.c6869 (neg2 b153) b25
  have b342 : ¬ v 342 := u3x0 h.g52.c7101 (neg2 b153) b25
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b5 : v 5 := u20x0 (d18033 v h) b163 (neg2 b267) b342 b314 b370 b270 b338 b366 b310 b274 (neg2 b20) b25 (neg2 b27) (neg2 b12) b75 b76 b41 b17 (neg2 b3)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b115 : ¬ v 115 := u9x0 (d18034 v h) b75 (neg2 b35) b76 b33 b189 b17 (neg2 b3) b18
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b151 : v 151 := u6x1 (d17569 v h) (neg2 b74) b115 b33 (neg2 b153) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b67 : ¬ v 67 := u2x1 (d16340 v h) (neg2 b151)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b156 : v 156 := u6x3 (d16890 v h) (neg2 b74) b18 b157 (neg2 b158) b154
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b71 : v 71 := u5x3 h.g16.c1898 b34 b37 b70 (neg2 b84)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b4 : v 4 := u3x2 h.g25.c3476 (neg2 b156) (neg2 b71)
  have b58 : v 58 := u14x0 (d17735 v h) b34 (neg2 b5) b75 b41 b161 b197 (neg2 b116) b76 b6 (neg2 b101) b17 (neg2 b3) b18
  exact u7x7 (d15918 v h) (neg2 b58) (neg2 b4) (neg2 b12) b77 (neg2 b2) b79 b80

theorem d18036 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 75 ∨ ¬ v 35 ∨ v 41 ∨ v 33 ∨ v 189 ∨ v 6 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b19 : v 19 := u7x0 (d17724 v h) (neg2 b163) (neg2 b75) b162 b6 (neg2 b74) (neg2 b69)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g0.c43 (neg2 b9) (neg2 b19) (neg2 b21)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b160 : v 160 := u10x3 (d17756 v h) b88 b161 b156 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b47 : ¬ v 47 := u4x3 h.g7.c633 (neg2 b35) (neg2 b39) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  exact u5x5 h.g17.c2147 b41 b45 b66 b47 b68

theorem d18037 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 74 ∨ v 76 ∨ v 6 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b27 : v 27 := u5x0 h.g14.c1686 b73 b74 b31 b76
  have b57 : v 57 := u8x1 (d17422 v h) (neg2 b25) (neg2 b27) b74 (neg2 b14) b76 b17 (neg2 b3)
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  exact u7x7 (d16650 v h) b76 b59 b6 b74 (neg2 b57) b73 (neg2 b3)

theorem d18038 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ ¬ v 21 ∨ v 5 ∨ ¬ v 27 ∨ v 25 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 106 ∨ v 115 ∨ ¬ v 35 ∨ v 33 ∨ v 111 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b84 : ¬ v 84 := u5x4 h.g15.c1826 b33 b37 (neg2 b82) b67
  have b68 : v 68 := u5x4 h.g15.c1825 b33 b37 (neg2 b82) b67
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d18039 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 67 ∨ ¬ v 13 ∨ ¬ v 27 ∨ v 25 ∨ ¬ v 70 ∨ ¬ v 14 ∨ ¬ v 35 ∨ v 33 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b66 : v 66 := u7x1 (d18026 v h) b67 (neg2 b116) b25 (neg2 b27) (neg2 b35) b33
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b7 : ¬ v 7 := u4x0 h.g0.c21 (neg2 b13) (neg2 b8) (neg2 b14)
  exact u3x3 h.g22.c3169 (neg2 b110) (neg2 b66) b7

theorem d18040 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 27 ∨ v 25 ∨ v 160 ∨ v 124 ∨ v 196 ∨ ¬ v 70 ∨ ¬ v 14 ∨ v 74 ∨ ¬ v 75 ∨ ¬ v 35 ∨ v 76 ∨ v 33 ∨ v 79 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b116 : ¬ v 116 := u10x0 (d18039 v h) b67 (neg2 b13) (neg2 b27) b25 (neg2 b70) (neg2 b14) (neg2 b35) b33 b79
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b21 : ¬ v 21 := u13x1 (d18038 v h) b116 b5 (neg2 b27) b25 b160 b124 b196 b106 b115 (neg2 b35) b33 b111
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b68 : v 68 := u5x2 (d16877 v h) b74 b21 b66 b17
  have b24 : v 24 := u5x4 h.g12.c1333 b17 b21 b66 (neg2 b75)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b126 : ¬ v 126 := u3x0 h.g24.c3284 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b19 : v 19 := u10x1 (d16293 v h) b5 b126 b162 b234 b198 b160 b196 b124 b106
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b40 : ¬ v 40 := u4x3 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  exact u5x5 h.g15.c1818 b33 b37 b66 b67 b40

theorem d18041 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ ¬ v 5 ∨ ¬ v 27 ∨ v 25 ∨ v 101 ∨ v 156 ∨ v 115 ∨ ¬ v 35 ∨ v 41 ∨ v 111 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  exact u2x2 (d12718 v h) b261 b158

theorem d18042 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 25 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 101 ∨ ¬ v 14 ∨ v 74 ∨ v 156 ∨ ¬ v 75 ∨ ¬ v 35 ∨ v 76 ∨ v 41 ∨ v 33 ∨ v 189 ∨ v 79 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b5 : v 5 := u15x0 (d18040 v h) (neg2 b27) b25 b160 b124 b196 (neg2 b70) (neg2 b14) b74 (neg2 b75) (neg2 b35) b76 b33 b79 b17
  have b116 : v 116 := u10x0 (d18041 v h) (neg2 b5) (neg2 b27) b25 b101 b156 b115 (neg2 b35) b41 b111
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b153 : v 153 := u8x2 (d18030 v h) (neg2 b5) b68 (neg2 b78) b25 (neg2 b27) (neg2 b35) b189
  exact u5x5 (d17164 v h) b25 (neg2 b78) (neg2 b153) b152 b151

theorem d18043 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 153 ∨ ¬ v 13 ∨ v 5 ∨ ¬ v 31 ∨ v 27 ∨ v 25 ∨ v 160 ∨ v 124 ∨ v 196 ∨ ¬ v 14 ∨ v 71 ∨ v 74 ∨ v 115 ∨ ¬ v 35 ∨ v 154 ∨ v 118 ∨ v 189 ∨ v 111 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b19 : v 19 := u10x1 (d16293 v h) b5 b126 b162 b234 b198 b160 b196 b124 b106
  have b9 : ¬ v 9 := u4x0 h.g0.c80 (neg2 b13) (neg2 b29) (neg2 b31)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b21 : ¬ v 21 := u4x1 h.g4.c407 (neg2 b19) (neg2 b35) (neg2 b37)
  have b26 : ¬ v 26 := u4x0 h.g6.c514 (neg2 b29) (neg2 b34) (neg2 b37)
  have b68 : v 68 := u5x2 (d16877 v h) b74 b21 b66 b17
  have b4 : v 4 := u9x1 (d15426 v h) b18 (neg2 b80) b101 b118 b111 b26 b27 b154
  have b2 : ¬ v 2 := u6x1 (d16665 v h) (neg2 b14) (neg2 b4) b153 b189 (neg2 b34)
  have b11 : ¬ v 11 := u4x3 (d14442 v h) b2 (neg2 b4) (neg2 b68)
  exact u4x4 (d7863 v h) b71 b2 b11 (neg2 b68)

theorem d18044 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 13 ∨ v 5 ∨ ¬ v 31 ∨ v 27 ∨ v 25 ∨ v 160 ∨ v 124 ∨ v 196 ∨ ¬ v 14 ∨ v 71 ∨ v 74 ∨ v 115 ∨ ¬ v 35 ∨ v 154 ∨ v 33 ∨ v 189 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b116 : v 116 := u21x0 (d18043 v h) b153 (neg2 b13) b5 (neg2 b31) b27 b25 b160 b124 b196 (neg2 b14) b71 b74 b115 (neg2 b35) b154 b118 b189 b111 b17 b18
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b7 : ¬ v 7 := u4x0 h.g0.c21 (neg2 b13) (neg2 b8) (neg2 b14)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b34 : ¬ v 34 := u8x1 (d12581 v h) b68 (neg2 b26) (neg2 b78) b33 b67 b66 b25
  have b2 : ¬ v 2 := u4x0 h.g0.c68 (neg2 b13) (neg2 b26) (neg2 b31)
  exact u5x5 h.g34.c4420 b2 b34 b153 b189 b225

theorem d18045 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 27 ∨ v 25 ∨ v 160 ∨ v 124 ∨ v 196 ∨ ¬ v 14 ∨ v 71 ∨ v 74 ∨ v 115 ∨ v 151 ∨ ¬ v 35 ∨ v 76 ∨ v 154 ∨ v 33 ∨ v 189 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b153 : v 153 := u20x0 (d18044 v h) (neg2 b13) b5 (neg2 b31) b27 b25 b160 b124 b196 (neg2 b14) b71 b74 b115 (neg2 b35) b154 b33 b189 b79 b17 b18
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b80 : ¬ v 80 := u6x0 (d17566 v h) b151 b115 b25 b33 (neg2 b153)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b7 : ¬ v 7 := u4x0 h.g0.c21 (neg2 b13) (neg2 b8) (neg2 b14)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b272 : v 272 := u4x2 (d17376 v h) b25 b271 b270
  exact u2x2 h.g46.c6520 (neg2 b272) b240

theorem d18046 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ ¬ v 5 ∨ v 27 ∨ v 25 ∨ v 74 ∨ ¬ v 75 ∨ ¬ v 35 ∨ v 76 ∨ v 41 ∨ v 33 ∨ v 6 ∨ v 111 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b2 : ¬ v 2 := u4x0 h.g1.c92 (neg2 b5) (neg2 b34) (neg2 b35)
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b26 : v 26 := u3x2 h.g26.c3486 (neg2 b157) (neg2 b80)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b4 : ¬ v 4 := u4x0 h.g2.c236 (neg2 b14) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b21 : v 21 := u5x1 (d16877 v h) b74 b68 b66 b17
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b19 : ¬ v 19 := u4x0 h.g4.c407 (neg2 b21) (neg2 b35) (neg2 b37)
  have b339 : ¬ v 339 := u7x0 (d14639 v h) (neg2 b267) (neg2 b21) (neg2 b37) b76 b74 b73
  have b69 : ¬ v 69 := u11x8 (d15700 v h) (neg2 b75) b124 b196 b160 b126 b162 b234 b198 b19 b6
  have b230 : ¬ v 230 := u6x0 (d17026 v h) b18 b337 b338 b339 (neg2 b75)
  have b43 : ¬ v 43 := u7x0 (d16532 v h) (neg2 b5) b72 (neg2 b34) (neg2 b35) b69 b71
  exact u5x5 h.g37.c4712 b6 b122 b43 (neg2 b199) b230

theorem d18047 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 43 ∨ v 13 ∨ ¬ v 8 ∨ v 80 ∨ ¬ v 5 ∨ v 77 ∨ ¬ v 14 ∨ ¬ v 35 ∨ v 189 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b36 : ¬ v 36 := u4x2 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b39)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  exact u7x7 (d17844 v h) b80 b44 (neg2 b43) b36 (neg2 b35) b77 b79

theorem d18048 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : ¬ v 41 := u6x0 (d18023 v h) b33 b189 b17 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : v 75 := u8x0 (d18035 v h) (neg2 b35) b76 b33 b189 b17 (neg2 b3) b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b74 : ¬ v 74 := u9x0 (d18036 v h) (neg2 b75) (neg2 b35) b41 b33 b189 b6 b17 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b25 : ¬ v 25 := u6x0 (d18037 v h) b74 b76 b6 b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : ¬ v 27 := u17x0 (d18042 v h) b25 b160 b124 b196 b101 (neg2 b14) b74 b156 (neg2 b75) (neg2 b35) b76 b41 b33 b189 b79 b17
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b5 : v 5 := u19x0 (d18045 v h) b27 b25 b160 b124 b196 (neg2 b14) b71 b74 b115 b151 (neg2 b35) b76 b154 b33 b189 b79 b17 b18
  have b116 : v 116 := u14x0 (d18046 v h) (neg2 b5) b27 b25 b74 (neg2 b75) (neg2 b35) b76 b41 b33 b6 b111 b17 b18
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b4 : ¬ v 4 := u4x0 h.g2.c236 (neg2 b14) (neg2 b26) (neg2 b31)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b43 : v 43 := u5x0 h.g18.c2252 b73 b74 (neg2 b87) b76
  have b153 : v 153 := u11x0 (d18047 v h) (neg2 b43) b13 (neg2 b8) b80 (neg2 b5) b77 (neg2 b14) (neg2 b35) b189 b79
  exact u5x5 (d17164 v h) b25 (neg2 b78) (neg2 b153) b152 b151

theorem d18049 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 12 ∨ v 75 ∨ v 35 ∨ v 76 ∨ v 41 ∨ v 189 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : v 153 := u5x2 h.g36.c4664 b5 b35 b189 b225
  have b163 : ¬ v 163 := u5x2 h.g36.c4673 b5 b35 b189 b225
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b370 : ¬ v 370 := u3x0 h.g54.c7333 (neg2 b153) b25
  have b314 : ¬ v 314 := u3x0 h.g49.c6869 (neg2 b153) b25
  have b342 : ¬ v 342 := u3x0 h.g52.c7101 (neg2 b153) b25
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  exact u20x20 (d18033 v h) b5 b163 (neg2 b267) b342 b314 b370 b270 b338 b366 b310 b274 (neg2 b20) b25 (neg2 b27) (neg2 b12) b75 b76 b41 b17 (neg2 b3)

theorem d18050 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 21 ∨ ¬ v 88 ∨ v 80 ∨ v 153 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 38 ∨ v 189 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b44 : ¬ v 44 := u4x2 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b45)
  have b46 : v 46 := u5x2 h.g18.c2349 b44 b77 b79 (neg2 b88)
  have b37 : ¬ v 37 := u4x0 h.g7.c639 (neg2 b38) (neg2 b45) (neg2 b46)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b11 : ¬ v 11 := u4x1 h.g1.c135 (neg2 b9) (neg2 b45) (neg2 b46)
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d18051 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 88 ∨ v 196 ∨ v 233 ∨ v 197 ∨ ¬ v 69 ∨ v 41 ∨ v 6 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  exact u4x4 (d8011 v h) b17 b235 b199 b41

theorem d18052 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 43 ∨ ¬ v 88 ∨ v 153 ∨ v 67 ∨ ¬ v 5 ∨ ¬ v 38 ∨ v 70 ∨ v 41 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b46 : v 46 := u5x2 h.g17.c2160 b41 b45 b67 (neg2 b88)
  have b47 : v 47 := u5x3 h.g17.c2229 b42 b45 b70 (neg2 b88)
  have b39 : ¬ v 39 := u4x1 h.g7.c642 (neg2 b38) (neg2 b46) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c129 (neg2 b5) (neg2 b43) (neg2 b47)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d18053 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 196 ∨ v 80 ∨ v 153 ∨ v 233 ∨ v 197 ∨ v 67 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 74 ∨ ¬ v 27 ∨ ¬ v 38 ∨ v 70 ∨ v 41 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b43 : v 43 := u9x0 (d18051 v h) (neg2 b88) b196 b233 b197 (neg2 b69) b41 b6 b17
  have b45 : v 45 := u10x0 (d18052 v h) (neg2 b43) (neg2 b88) b153 b67 (neg2 b5) (neg2 b38) b70 b41 b189
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b21 : ¬ v 21 := u10x1 (d18050 v h) (neg2 b45) (neg2 b88) b80 b153 (neg2 b20) b77 (neg2 b38) b189 b79
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b36 : ¬ v 36 := u4x2 h.g5.c414 (neg2 b20) (neg2 b24) (neg2 b40)
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d18054 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 80 ∨ v 161 ∨ v 87 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 69 ∨ ¬ v 106 ∨ v 85 ∨ v 6 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b160 : v 160 := u10x3 (d17756 v h) b88 b161 b156 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b44 : v 44 := u5x0 h.g18.c2339 b77 (neg2 b86) b79 b80
  exact u4x4 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b43) (neg2 b44)

theorem d18055 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 110 ∨ v 75 ∨ v 76 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b19 : v 19 := u3x2 h.g28.c3734 (neg2 b196) (neg2 b74)
  have b51 : v 51 := u5x0 h.g19.c2583 b73 (neg2 b90) b75 b76
  have b52 : v 52 := u3x2 h.g22.c3174 (neg2 b110) (neg2 b90)
  exact u4x4 h.g5.c462 (neg2 b19) (neg2 b20) (neg2 b51) (neg2 b52)

theorem d18056 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 153 ∨ v 161 ∨ v 233 ∨ v 197 ∨ v 87 ∨ v 67 ∨ v 196 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 106 ∨ ¬ v 38 ∨ v 70 ∨ v 41 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : v 88 := u13x0 (d18054 v h) b80 b161 b87 (neg2 b20) b77 (neg2 b69) (neg2 b106) b85 b6 b79 b17 b18
  exact u20x20 (d18053 v h) (neg2 b88) b196 b80 b153 b233 b197 b67 (neg2 b5) (neg2 b20) (neg2 b78) b25 (neg2 b74) (neg2 b27) (neg2 b38) b70 b41 b189 b6 b79 b17

theorem d18057 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 29 ∨ v 153 ∨ v 233 ∨ v 197 ∨ v 67 ∨ v 196 ∨ ¬ v 5 ∨ ¬ v 27 ∨ ¬ v 38 ∨ v 70 ∨ v 41 ∨ v 189 ∨ v 6 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b43 : v 43 := u9x0 (d18051 v h) (neg2 b88) b196 b233 b197 (neg2 b69) b41 b6 b17
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  exact u10x10 (d18052 v h) b45 (neg2 b43) (neg2 b88) b153 b67 (neg2 b5) (neg2 b38) b70 b41 b189

theorem d18058 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 161 ∨ v 87 ∨ ¬ v 110 ∨ ¬ v 69 ∨ ¬ v 106 ∨ v 85 ∨ v 6 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b160 : v 160 := u10x3 (d17756 v h) b88 b161 b156 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b44 : v 44 := u3x2 h.g22.c3173 (neg2 b110) (neg2 b86)
  exact u4x4 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b43) (neg2 b44)

theorem d18059 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 88 ∨ v 161 ∨ v 233 ∨ v 197 ∨ v 87 ∨ v 67 ∨ v 196 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 106 ∨ ¬ v 38 ∨ v 70 ∨ v 41 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b80 : v 80 := u22x0 (d18056 v h) b153 b161 b233 b197 b87 b67 b196 (neg2 b5) (neg2 b20) (neg2 b78) b25 (neg2 b27) (neg2 b106) (neg2 b38) b70 b41 b189 b6 b79 b17 b18
  have b29 : ¬ v 29 := u15x1 (d18057 v h) (neg2 b88) b153 b233 b197 b67 b196 (neg2 b5) (neg2 b27) (neg2 b38) b70 b41 b189 b6 b17
  exact u5x5 h.g14.c1582 b25 b29 (neg2 b78) b67 (neg2 b80)

theorem d18060 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 196 ∨ ¬ v 5 ∨ ¬ v 110 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 106 ∨ ¬ v 38 ∨ ¬ v 12 ∨ v 70 ∨ v 35 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b41 : ¬ v 41 := u6x0 (d18023 v h) b33 b189 b17 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b88 : v 88 := u10x0 (d18058 v h) b161 b87 (neg2 b110) (neg2 b69) (neg2 b106) b85 b6 b17 b18
  have b43 : v 43 := u9x0 (d18051 v h) (neg2 b88) b196 b233 b197 (neg2 b69) b41 b6 b17
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b153 : v 153 := u22x0 (d18059 v h) (neg2 b88) b161 b233 b197 b87 b67 b196 (neg2 b5) (neg2 b20) (neg2 b78) b25 (neg2 b27) (neg2 b106) (neg2 b38) b70 b41 b189 b6 b79 b17 b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b345 : ¬ v 345 := u3x0 h.g52.c7126 (neg2 b153) b33
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b68 : ¬ v 68 := u2x0 (d16341 v h) (neg2 b152)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b198 : v 198 := u6x4 (d17227 v h) b6 (neg2 b69) b196 (neg2 b199) b197
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b252 : v 252 := u4x0 (d17034 v h) (neg2 b83) b346 b345
  have b235 : ¬ v 235 := u5x1 (d17039 v h) b35 (neg2 b83) b346 b345
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b157 : v 157 := u6x2 (d16890 v h) (neg2 b74) b18 b156 (neg2 b158) b154
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b46 : v 46 := u5x2 h.g17.c2160 b41 b45 b67 (neg2 b88)
  have b47 : v 47 := u5x3 h.g17.c2229 b42 b45 b70 (neg2 b88)
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b14 : ¬ v 14 := u4x1 h.g3.c306 (neg2 b12) (neg2 b46) (neg2 b47)
  have b4 : ¬ v 4 := u4x1 h.g3.c309 (neg2 b3) (neg2 b49) (neg2 b50)
  have b280 : v 280 := u6x5 (d16919 v h) b4 (neg2 b158) b279 (neg2 b69) b277
  exact u3x3 h.g46.c6592 (neg2 b280) (neg2 b252) b14

theorem d18061 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 87 ∨ v 234 ∨ v 198 ∨ v 196 ∨ ¬ v 69 ∨ v 41 ∨ v 6 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  exact u4x4 (d8011 v h) b17 b235 b199 b41

theorem d18062 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 160 ∨ ¬ v 29 ∨ v 80 ∨ ¬ v 116 ∨ v 196 ∨ ¬ v 5 ∨ v 77 ∨ ¬ v 74 ∨ ¬ v 27 ∨ ¬ v 12 ∨ v 70 ∨ v 35 ∨ v 41 ∨ v 118 ∨ v 6 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b161 : v 161 := u10x1 (d17756 v h) b88 b156 b160 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b83 : ¬ v 83 := u3x1 h.g26.c3512 (neg2 b161) b35
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b43 : v 43 := u9x0 (d18061 v h) (neg2 b87) b234 b198 b196 (neg2 b69) b41 b6 b17
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b72 : v 72 := u7x4 (d16599 v h) (neg2 b43) (neg2 b5) (neg2 b27) (neg2 b29) b70 b71
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b4 : v 4 := u3x2 h.g23.c3252 (neg2 b121) (neg2 b72)
  have b58 : v 58 := u12x0 (d17722 v h) b158 (neg2 b121) b228 b35 (neg2 b5) b41 (neg2 b116) b6 (neg2 b101) b17 b18
  exact u7x7 (d15918 v h) (neg2 b58) (neg2 b4) (neg2 b12) b77 (neg2 b2) b79 b80

theorem d18064 (v : Nat → Prop) (h : Inputs v) : v 160 ∨ v 156 ∨ v 153 ∨ ¬ v 116 ∨ v 196 ∨ ¬ v 5 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 74 ∨ ¬ v 27 ∨ ¬ v 12 ∨ v 70 ∨ v 35 ∨ v 41 ∨ v 118 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : ¬ v 160 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b29 : ¬ v 29 := u19x2 (d18062 v h) b156 b160 b80 (neg2 b116) b196 (neg2 b5) b77 (neg2 b74) (neg2 b27) (neg2 b12) b70 b35 b41 b118 b6 b79 b17 b18
  have b161 : v 161 := u10x1 (d17756 v h) b88 b156 b160 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b31 : v 31 := u5x3 h.g14.c1587 b25 b29 (neg2 b78) b68
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  have b32 : v 32 := u5x4 h.g14.c1655 b26 b29 b70 b71
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c532 (neg2 b31) (neg2 b32) (neg2 b39)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d18065 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ v 80 ∨ ¬ v 20 ∨ v 77 ∨ ¬ v 106 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b44 : v 44 := u5x0 h.g18.c2339 b77 (neg2 b86) b79 b80
  exact u4x4 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b43) (neg2 b44)

theorem d18066 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 156 ∨ v 234 ∨ ¬ v 5 ∨ v 75 ∨ v 76 ∨ v 41 ∨ v 6 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  have b233 : ¬ v 233 := u3x0 h.g31.c3978 (neg2 b91) b51
  have b49 : ¬ v 49 := u4x2 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b54)
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  exact u4x4 (d8017 v h) b17 b235 b41 b49

theorem d18067 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 234 ∨ v 198 ∨ ¬ v 5 ∨ v 75 ∨ v 76 ∨ v 41 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b27 : v 27 := u9x0 (d17927 v h) (neg2 b12) b75 b112 (neg2 b106) b76 b111 b73 (neg2 b3)
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b25 : ¬ v 25 := u8x2 (d17778 v h) (neg2 b27) b75 b6 b76 (neg2 b69) b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b196 : ¬ v 196 := u5x0 (d18055 v h) (neg2 b110) b75 b76 b73
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : v 43 := u9x0 (d18061 v h) (neg2 b87) b234 b198 b196 (neg2 b69) b41 b6 b17
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b91 : ¬ v 91 := u10x0 (d18066 v h) (neg2 b156) b234 (neg2 b5) b75 b76 b41 b6 b17 (neg2 b3)
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b59 : v 59 := u7x1 (d17677 v h) b75 (neg2 b57) b76 b6 b73 (neg2 b3)
  have b58 : v 58 := u5x1 (d8903 v h) b18 (neg2 b266) b199 b42
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d18068 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : ¬ v 35 := u7x0 (d18048 v h) b76 b33 b189 b17 (neg2 b3) b18
  have b41 : ¬ v 41 := u6x0 (d18023 v h) b33 b189 b17 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b82 : ¬ v 82 := u5x2 h.g16.c1933 b35 b73 b75 b76
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b27 : v 27 := u9x0 (d17927 v h) (neg2 b12) b75 b112 (neg2 b106) b76 b111 b73 (neg2 b3)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b25 : ¬ v 25 := u8x2 (d17778 v h) (neg2 b27) b75 b6 b76 (neg2 b69) b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b5 : v 5 := u12x0 (d18049 v h) (neg2 b20) b25 (neg2 b27) (neg2 b12) b75 b35 b76 b41 b189 b17 (neg2 b3)
  have b196 : ¬ v 196 := u5x0 (d18055 v h) (neg2 b110) b75 b76 b73
  have b115 : ¬ v 115 := u16x0 (d18060 v h) b196 (neg2 b5) (neg2 b110) b25 (neg2 b27) (neg2 b106) (neg2 b38) (neg2 b12) b70 b35 b33 b189 b17 (neg2 b3) b18
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b160 : ¬ v 160 := u6x0 (d18065 v h) b80 (neg2 b20) b77 (neg2 b106) b79
  have b156 : ¬ v 156 := u10x0 (d18067 v h) b234 b198 (neg2 b5) b75 b76 b41 b17 (neg2 b3) b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b153 : v 153 := u20x2 (d18064 v h) b160 b156 (neg2 b116) b196 (neg2 b5) (neg2 b78) b25 (neg2 b74) (neg2 b27) (neg2 b12) b70 b35 b41 b118 b189 b6 b79 b17 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  exact u3x3 (d17360 v h) b17 b266 b267

theorem d18069 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 75 ∨ v 35 ∨ v 41 ∨ v 33 ∨ v 189 ∨ v 6 ∨ v 111 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b19 : v 19 := u8x0 (d17719 v h) b162 b198 (neg2 b75) b6 (neg2 b74) (neg2 b69) b17
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b20 : ¬ v 20 := u6x4 (d17833 v h) (neg2 b19) (neg2 b5) b153 (neg2 b21) b189
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b58 : v 58 := u12x0 (d17722 v h) b158 (neg2 b121) b228 b35 (neg2 b5) b41 (neg2 b116) b6 (neg2 b101) b17 b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b199 : ¬ v 199 := u5x3 h.g37.c4759 b6 b35 (neg2 b163) b59
  exact u4x4 (d8013 v h) b41 b57 b17 b199

theorem d18070 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 160 ∨ v 196 ∨ ¬ v 70 ∨ v 83 ∨ ¬ v 39 ∨ v 25 ∨ ¬ v 14 ∨ v 115 ∨ v 151 ∨ ¬ v 75 ∨ v 35 ∨ v 33 ∨ v 189 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b153 : v 153 := u5x2 h.g36.c4664 b5 b35 b189 b225
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b80 : ¬ v 80 := u6x0 (d17566 v h) b151 b115 b25 b33 (neg2 b153)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b36 : ¬ v 36 := u4x2 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b39)
  have b82 : v 82 := u4x1 h.g15.c1761 b81 b83 b84
  exact u3x3 h.g22.c3172 (neg2 b110) (neg2 b82) b36

theorem d18071 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 44 ∨ ¬ v 82 ∨ ¬ v 70 ∨ v 77 ∨ ¬ v 39 ∨ ¬ v 14 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u4x0 h.g7.c637 (neg2 b39) (neg2 b44) (neg2 b47)
  have b8 : ¬ v 8 := u4x0 h.g3.c301 (neg2 b14) (neg2 b44) (neg2 b47)
  have b40 : v 40 := u5x4 h.g17.c2016 b36 b77 (neg2 b82) b79
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  exact u4x4 h.g3.c280 (neg2 b14) (neg2 b16) (neg2 b39) (neg2 b40)

theorem d18072 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 66 ∨ ¬ v 82 ∨ v 78 ∨ v 153 ∨ ¬ v 5 ∨ ¬ v 70 ∨ v 77 ∨ ¬ v 39 ∨ ¬ v 14 ∨ v 74 ∨ v 76 ∨ v 41 ∨ v 189 ∨ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b44 : v 44 := u5x0 h.g18.c2331 b77 b78 b79 (neg2 b88)
  have b47 : ¬ v 47 := u8x0 (d18071 v h) (neg2 b44) (neg2 b82) (neg2 b70) b77 (neg2 b39) (neg2 b14) b79
  have b43 : v 43 := u5x0 h.g18.c2255 b73 b74 b47 b76
  have b45 : v 45 := u5x1 h.g17.c2148 b41 b66 b47 (neg2 b88)
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  exact u4x4 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44) (neg2 b45)

theorem d18073 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 153 ∨ ¬ v 5 ∨ v 101 ∨ ¬ v 39 ∨ v 25 ∨ ¬ v 14 ∨ v 74 ∨ v 156 ∨ v 120 ∨ v 115 ∨ v 76 ∨ v 41 ∨ v 118 ∨ v 189 ∨ v 79 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b88 : ¬ v 88 := u16x0 (d18072 v h) b66 (neg2 b82) b78 b153 (neg2 b5) (neg2 b70) b77 (neg2 b39) (neg2 b14) b74 b76 b41 b189 b79 b73
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b26 : v 26 := u3x2 h.g23.c3254 (neg2 b121) (neg2 b80)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  exact u5x5 h.g14.c1686 b27 b73 b74 b31 b76

theorem d18074 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 157 ∨ v 153 ∨ ¬ v 70 ∨ ¬ v 39 ∨ ¬ v 14 ∨ v 156 ∨ v 154 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d18075 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 5 ∨ v 25 ∨ v 74 ∨ ¬ v 75 ∨ v 35 ∨ v 76 ∨ v 41 ∨ v 81 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b83 : ¬ v 83 := u5x3 h.g16.c1927 b35 b73 b74 b76
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : ¬ v 80 := u17x0 (d18073 v h) b153 (neg2 b5) b101 (neg2 b39) b25 (neg2 b14) b74 b156 b120 b115 b76 b41 b118 b189 b79 b73
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b36 : ¬ v 36 := u4x2 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b39)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b2 : v 2 := u9x0 (d18074 v h) b157 b153 (neg2 b70) (neg2 b39) (neg2 b14) b156 b154 b189
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b34 : ¬ v 34 := u4x2 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b39)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b69 : ¬ v 69 := u11x1 (d18017 v h) b4 b35 b156 b228 b192 (neg2 b70) b193 b157 b229 b6
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b19 : v 19 := u3x2 h.g26.c3510 (neg2 b161) (neg2 b75)
  have b43 : v 43 := u5x0 h.g18.c2252 b73 b74 (neg2 b87) b76
  exact u7x7 (d16014 v h) (neg2 b19) (neg2 b43) (neg2 b22) b77 (neg2 b5) b79 b80

theorem d18076 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : ¬ v 41 := u6x0 (d18023 v h) b33 b189 b17 (neg2 b3) b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b35 : ¬ v 35 := u7x0 (d18048 v h) b76 b33 b189 b17 (neg2 b3) b18
  have b75 : v 75 := u7x0 (d18068 v h) b76 b33 b189 b17 (neg2 b3) b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b74 : ¬ v 74 := u10x0 (d18069 v h) (neg2 b75) b35 b41 b33 b189 b6 b111 b17 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b25 : ¬ v 25 := u6x0 (d18037 v h) b74 b76 b6 b17 (neg2 b3)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b83 : ¬ v 83 := u5x3 h.g16.c1927 b35 b73 b74 b76
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b5 : v 5 := u15x0 (d18070 v h) b160 b196 (neg2 b70) b83 (neg2 b39) b25 (neg2 b14) b115 b151 (neg2 b75) b35 b33 b189 b79
  have b153 : v 153 := u14x0 (d18075 v h) (neg2 b5) b25 b74 (neg2 b75) b35 b76 b41 b81 b189 b6 b79 b17 b18
  have b80 : ¬ v 80 := u6x0 (d17566 v h) b151 b115 b25 b33 (neg2 b153)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b152 : v 152 := u5x3 (d17164 v h) b25 (neg2 b78) (neg2 b153) b151
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  exact u2x2 h.g25.c3449 (neg2 b152) b88

theorem d18077 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 35 ∨ ¬ v 76 ∨ v 41 ∨ v 33 ∨ v 189 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b19 : v 19 := u6x0 (d17895 v h) (neg2 b163) b161 b85 (neg2 b74) (neg2 b76)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g0.c43 (neg2 b9) (neg2 b19) (neg2 b21)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b160 : v 160 := u5x4 (d17169 v h) b85 (neg2 b163) b161 b162
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b48 : ¬ v 48 := u4x3 h.g7.c634 (neg2 b35) (neg2 b40) (neg2 b43)
  exact u5x5 h.g17.c2143 b41 b45 b66 b67 b48

theorem d18078 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : v 76 := u6x0 (d18076 v h) b33 b189 b17 (neg2 b3) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b41 : ¬ v 41 := u6x0 (d18023 v h) b33 b189 b17 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u8x0 (d18077 v h) (neg2 b35) (neg2 b76) b41 b33 b189 b17 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b2 : ¬ v 2 := u14x1 (d18010 v h) (neg2 b35) (neg2 b21) b153 (neg2 b34) b71 (neg2 b75) b106 (neg2 b76) b81 b189 b6 (neg2 b3) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d18079 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 35 ∨ ¬ v 76 ∨ v 154 ∨ v 33 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b19 : v 19 := u8x0 (d17999 v h) b161 b197 (neg2 b69) (neg2 b74) (neg2 b76) b6 b17
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b20 : ¬ v 20 := u6x4 (d17833 v h) (neg2 b19) (neg2 b5) b153 (neg2 b21) b189
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b77 : v 77 := u5x1 h.g13.c1446 b20 (neg2 b74) b79 (neg2 b76)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b34 : v 34 := u12x0 (d17747 v h) b35 b190 b226 (neg2 b83) b193 b157 b229 b6 (neg2 b74) b154 b18
  have b29 : ¬ v 29 := u7x0 (d9232 v h) b189 b225 b153 (neg2 b34) (neg2 b26) (neg2 b2)
  have b30 : ¬ v 30 := u7x0 (d9148 v h) b189 (neg2 b34) b225 b153 (neg2 b26) (neg2 b2)
  have b32 : v 32 := u5x4 h.g15.c1754 b27 b29 b30 b75
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d18080 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b41 : ¬ v 41 := u6x0 (d18023 v h) b33 b189 b17 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b76 : v 76 := u6x0 (d18076 v h) b33 b189 b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b35 : ¬ v 35 := u6x0 (d18078 v h) b33 b189 b17 (neg2 b3) b18
  have b74 : ¬ v 74 := u10x0 (d18079 v h) b35 (neg2 b76) b154 b33 b189 b6 b79 b17 b18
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
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b4 : v 4 := u6x0 (d16881 v h) (neg2 b70) (neg2 b122) b121 b120 b118
  exact u8x8 (d18018 v h) (neg2 b4) (neg2 b2) b153 (neg2 b34) (neg2 b70) b189 b6 b73

theorem d18081 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 74 ∨ ¬ v 35 ∨ ¬ v 41 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b33 : v 33 := u5x0 (d18080 v h) b189 b17 (neg2 b3) b18
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b75 : v 75 := u7x1 (d16839 v h) b43 b6 b76 (neg2 b69) (neg2 b41) b73
  have b115 : ¬ v 115 := u9x1 (d17928 v h) (neg2 b35) (neg2 b74) b76 (neg2 b41) b189 b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b46 : ¬ v 46 := u12x0 (d17939 v h) b25 (neg2 b75) (neg2 b116) (neg2 b69) (neg2 b74) b76 (neg2 b41) b6 b79 b17 (neg2 b3)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b36 : ¬ v 36 := u4x1 h.g7.c619 (neg2 b33) (neg2 b41) (neg2 b44)
  have b12 : v 12 := u5x2 h.g11.c1162 b6 (neg2 b69) b14 b76
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  exact u4x4 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33) (neg2 b38)

theorem d18082 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 75 ∨ ¬ v 69 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 33 ∨ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b46 : ¬ v 46 := u9x0 (d17996 v h) (neg2 b25) b27 (neg2 b69) b75 (neg2 b41) b6 b73 (neg2 b3)
  have b48 : ¬ v 48 := u9x0 (d17997 v h) (neg2 b25) b27 (neg2 b69) b75 (neg2 b41) b6 b73 (neg2 b3)
  exact u5x5 h.g18.c2269 b43 b73 b46 b75 b48

theorem d18083 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 77 ∨ ¬ v 76 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 41 ∨ ¬ v 33 ∨ v 6 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b46 : ¬ v 46 := u11x1 (d17987 v h) b80 b77 (neg2 b69) (neg2 b74) (neg2 b76) (neg2 b41) b6 b79 b17 (neg2 b3)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b41) (neg2 b44)
  have b36 : ¬ v 36 := u4x1 h.g7.c619 (neg2 b33) (neg2 b41) (neg2 b44)
  have b12 : v 12 := u5x2 h.g11.c1210 b8 b77 b79 b80
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  exact u4x4 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33) (neg2 b38)

theorem d18084 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 36 ∨ v 196 ∨ v 162 ∨ v 234 ∨ v 198 ∨ v 37 ∨ v 5 ∨ ¬ v 20 ∨ v 121 ∨ v 118 ∨ ¬ v 74 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 33 ∨ v 6 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : v 161 := u6x3 (d17171 v h) b6 (neg2 b69) (neg2 b163) b162 b160
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b42 : v 42 := u3x2 h.g23.c3247 (neg2 b120) (neg2 b87)
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b34 : ¬ v 34 := u4x1 h.g7.c617 (neg2 b33) (neg2 b41) (neg2 b42)
  have b40 : v 40 := u5x4 h.g16.c1899 b34 b37 b70 b71
  have b48 : ¬ v 48 := u4x3 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41)
  have b24 : ¬ v 24 := u4x1 h.g5.c414 (neg2 b20) (neg2 b36) (neg2 b40)
  exact u5x5 h.g44.c6253 b24 b127 b48 b199 b235

theorem d18085 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 80 ∨ ¬ v 78 ∨ ¬ v 20 ∨ v 25 ∨ ¬ v 76 ∨ v 118 ∨ v 154 ∨ ¬ v 74 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 33 ∨ v 189 ∨ v 6 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b5 : ¬ v 5 := u8x3 (d17795 v h) b153 b67 (neg2 b35) (neg2 b78) b25 (neg2 b27) b189
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b261 : ¬ v 261 := u18x0 (d18084 v h) (neg2 b36) b196 b162 b234 b198 b37 b5 (neg2 b20) b121 b118 (neg2 b74) b43 (neg2 b41) (neg2 b33) b6 b17 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b156 : v 156 := u6x3 (d16890 v h) (neg2 b74) b18 b157 (neg2 b158) b154
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  exact u5x5 (d17224 v h) b5 b196 (neg2 b199) b198 b197

theorem d18086 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 35 ∨ ¬ v 41 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u5x0 (d18080 v h) b189 b17 (neg2 b3) b18
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b76 : v 76 := u8x0 (d18081 v h) (neg2 b74) (neg2 b35) (neg2 b41) b189 b17 (neg2 b3) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b75 : ¬ v 75 := u4x1 (d16437 v h) (neg2 b76) b17 (neg2 b74)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b25 : ¬ v 25 := u9x0 (d18082 v h) b75 (neg2 b69) (neg2 b35) (neg2 b41) (neg2 b33) b6 b73 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b80 : v 80 := u11x0 (d18083 v h) b77 (neg2 b76) (neg2 b69) (neg2 b74) (neg2 b41) (neg2 b33) b6 b79 b17 (neg2 b3)
  have b153 : v 153 := u16x0 (d18085 v h) (neg2 b80) (neg2 b78) (neg2 b20) b25 (neg2 b76) b118 b154 (neg2 b74) (neg2 b35) (neg2 b41) (neg2 b33) b189 b6 b17 b18
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b151 : v 151 := u5x4 (d17163 v h) (neg2 b74) b17 (neg2 b153) b152
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  exact u6x6 (d17227 v h) b6 (neg2 b69) b196 (neg2 b199) b198 b197

theorem d18087 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 74 ∨ v 43 ∨ ¬ v 41 ∨ v 6 ∨ v 73 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  exact u4x4 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41) (neg2 b47)

theorem d18088 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 41 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u5x0 (d18080 v h) b189 b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b74 : ¬ v 74 := u7x0 (d18086 v h) (neg2 b35) (neg2 b41) b189 b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b76 : v 76 := u7x0 (d18087 v h) b74 b43 (neg2 b41) b6 b73 (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b153 : ¬ v 153 := u7x4 (d17580 v h) (neg2 b76) b151 b115 (neg2 b33) b17 b18
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b2 : v 2 := u6x0 (d18009 v h) b156 b101 b157 (neg2 b41) (neg2 b3)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b27 : ¬ v 27 := u14x3 (d17518 v h) b5 (neg2 b21) b115 (neg2 b75) b160 b124 b196 b106 (neg2 b33) b116 (neg2 b76) b153 b189
  have b19 : v 19 := u7x0 (d17516 v h) b5 b160 b124 b196 b106 (neg2 b76)
  have b77 : v 77 := u8x1 (d18008 v h) (neg2 b19) (neg2 b35) (neg2 b21) b153 (neg2 b75) (neg2 b76) b189
  have b22 : ¬ v 22 := u6x1 (d17903 v h) (neg2 b19) (neg2 b35) b153 (neg2 b21) b189
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b69 : v 69 := u5x1 h.g12.c1374 b18 b22 b71 (neg2 b76)
  have b118 : v 118 := u22x16 (d18016 v h) b43 (neg2 b69) b27 (neg2 b25) (neg2 b2) b153 (neg2 b34) b228 b192 b120 (neg2 b70) b74 b193 b121 b229 (neg2 b41) b189 b6 b79 b73 (neg2 b3)
  exact u3x3 h.g23.c3228 (neg2 b118) (neg2 b69) b4

theorem d18089 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 74 ∨ ¬ v 41 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u5x0 (d18080 v h) b189 b17 (neg2 b3) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b35 : ¬ v 35 := u6x0 (d18088 v h) (neg2 b41) b189 b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b75 : v 75 := u6x0 (d17759 v h) b35 b76 (neg2 b33) b6 b73
  have b115 : ¬ v 115 := u9x0 (d17931 v h) (neg2 b74) b76 (neg2 b41) b118 b189 b17 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b46 : ¬ v 46 := u12x0 (d17939 v h) b25 (neg2 b75) (neg2 b116) (neg2 b69) (neg2 b74) b76 (neg2 b41) b6 b79 b17 (neg2 b3)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b41) (neg2 b44)
  have b36 : ¬ v 36 := u4x1 h.g7.c619 (neg2 b33) (neg2 b41) (neg2 b44)
  have b12 : v 12 := u5x2 h.g11.c1210 b8 b77 b79 b80
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  exact u4x4 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33) (neg2 b38)

theorem d18090 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 83 ∨ v 193 ∨ v 157 ∨ v 229 ∨ ¬ v 101 ∨ v 35 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : v 226 := u13x2 (d17771 v h) (neg2 b26) b35 (neg2 b25) (neg2 b83) b193 b157 b229 (neg2 b33) b6 (neg2 b101) (neg2 b3) b18
  exact u3x3 h.g31.c3924 (neg2 b226) (neg2 b69) b4

theorem d18091 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 41 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : ¬ v 35 := u6x0 (d18088 v h) (neg2 b41) b189 b17 (neg2 b3) b18
  have b33 : v 33 := u5x0 (d18080 v h) b189 b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b76 : v 76 := u7x0 (d18089 v h) (neg2 b74) (neg2 b41) b189 b17 (neg2 b3) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b19 : v 19 := u8x0 (d17999 v h) b161 b197 (neg2 b69) (neg2 b74) (neg2 b76) b6 b17
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b77 : ¬ v 77 := u11x0 (d18090 v h) (neg2 b83) b193 b157 b229 (neg2 b101) b35 (neg2 b33) b6 (neg2 b3) b18
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b80 : v 80 := u11x0 (d18083 v h) b77 (neg2 b76) (neg2 b69) (neg2 b74) (neg2 b41) (neg2 b33) b6 b79 b17 (neg2 b3)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b25 : v 25 := u5x0 h.g14.c1582 b29 (neg2 b78) b67 (neg2 b80)
  have b31 : v 31 := u5x3 h.g14.c1669 b26 b29 (neg2 b78) (neg2 b80)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  exact u5x5 h.g43.c5820 b13 b39 b47 b189 b225

theorem d18095 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 161 ∨ v 162 ∨ v 4 ∨ v 120 ∨ v 160 ∨ ¬ v 70 ∨ v 121 ∨ v 35 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b118 : v 118 := u6x5 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  exact u6x6 (d17174 v h) (neg2 b81) b35 (neg2 b163) b161 b162 b160

theorem d18096 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b33 : v 33 := u5x0 (d18080 v h) b189 b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b35 : ¬ v 35 := u6x0 (d18088 v h) (neg2 b41) b189 b17 (neg2 b3) b18
  have b74 : ¬ v 74 := u6x0 (d18091 v h) (neg2 b41) b189 b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b76 : v 76 := u7x0 (d14814 v h) b6 b35 (neg2 b3) b74 (neg2 b33) b73
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b153 : ¬ v 153 := u7x4 (d17580 v h) (neg2 b76) b151 b115 (neg2 b33) b17 b18
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b69 : ¬ v 69 := u11x1 (d18017 v h) b4 b35 b156 b228 b192 (neg2 b70) b193 b157 b229 b6
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b19 : ¬ v 19 := u6x0 (d18020 v h) (neg2 b22) (neg2 b5) (neg2 b21) b153 b189
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b261 : ¬ v 261 := u10x0 (d18095 v h) b161 b162 b4 b120 b160 (neg2 b70) b121 b35 b17
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b50 : v 50 := u3x2 h.g25.c3464 (neg2 b154) (neg2 b89)
  exact u4x4 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d18097 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 75 ∨ v 25 ∨ ¬ v 35 ∨ v 41 ∨ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b160 : ¬ v 160 := u6x0 (d18065 v h) b80 (neg2 b20) b77 (neg2 b106) b79
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b161 : v 161 := u10x1 (d17756 v h) b88 b156 b160 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b19 : v 19 := u3x2 h.g26.c3510 (neg2 b161) (neg2 b75)
  have b5 : ¬ v 5 := u8x0 (d18030 v h) b68 b153 (neg2 b78) b25 (neg2 b27) (neg2 b35) b189
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  exact u5x5 h.g13.c1572 b25 b29 b66 b67 b68

theorem d18098 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 35 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : ¬ v 41 := u5x0 (d18096 v h) b189 b17 (neg2 b3) b18
  have b33 : v 33 := u5x0 (d18080 v h) b189 b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b75 : v 75 := u7x0 (d17768 v h) b41 b76 (neg2 b33) b6 b73 (neg2 b3)
  have b74 : ¬ v 74 := u10x0 (d18097 v h) (neg2 b75) b25 (neg2 b35) b41 b189 b6 b79 b17 b18
  have b57 : ¬ v 57 := u6x1 (d14817 v h) b76 b73 (neg2 b3) b74 (neg2 b33)
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  exact u5x5 h.g19.c2580 b51 b73 b74 b55 b76

theorem d18099 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 310 ∨ v 247 ∨ ¬ v 9 ∨ v 37 ∨ v 158 ∨ ¬ v 115 ∨ ¬ v 74 ∨ v 229 ∨ ¬ v 35 ∨ ¬ v 33 ∨ v 111 ∨ v 309 ∨ v 73 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b311 : v 311 := u5x3 (d16971 v h) b248 b310 (neg2 b74) b309
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b194 : ¬ v 194 := u3x1 h.g49.c6845 (neg2 b311) b18
  exact u5x5 h.g40.c5233 b10 b37 b158 b194 b230

theorem d18100 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 76 ∨ ¬ v 35 ∨ v 41 ∨ ¬ v 33 ∨ v 189 ∨ v 79 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b115 : v 115 := u4x1 (d17107 v h) b116 (neg2 b74) b17
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b19 : v 19 := u6x0 (d17895 v h) (neg2 b163) b161 b85 (neg2 b74) (neg2 b76)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b22 : ¬ v 22 := u6x1 (d17903 v h) (neg2 b19) (neg2 b35) b153 (neg2 b21) b189
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b25 : ¬ v 25 := u15x0 (d18099 v h) b310 b247 (neg2 b9) b37 b158 (neg2 b115) (neg2 b74) b229 (neg2 b35) (neg2 b33) b111 b309 b73 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d18101 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : ¬ v 41 := u5x0 (d18096 v h) b189 b17 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b33 : v 33 := u5x0 (d18080 v h) b189 b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : v 76 := u6x0 (d18098 v h) (neg2 b35) b189 b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b74 : ¬ v 74 := u9x0 (d18100 v h) (neg2 b76) (neg2 b35) b41 (neg2 b33) b189 b79 b17 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b153 : ¬ v 153 := u7x4 (d17580 v h) (neg2 b76) b151 b115 (neg2 b33) b17 b18
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b118 : v 118 := u6x5 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b69 : ¬ v 69 := u3x1 h.g23.c3228 (neg2 b118) b4
  have b19 : v 19 := u7x0 (d17516 v h) b5 b160 b124 b196 b106 (neg2 b76)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  exact u6x6 (d17903 v h) (neg2 b19) (neg2 b22) (neg2 b35) b153 (neg2 b21) b189

theorem d18102 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b35 : ¬ v 35 := u5x0 (d18101 v h) b189 b17 (neg2 b3) b18
  have b41 : ¬ v 41 := u5x0 (d18096 v h) b189 b17 (neg2 b3) b18
  have b33 : v 33 := u5x0 (d18080 v h) b189 b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b74 : v 74 := u7x4 (d14814 v h) b76 b6 b35 (neg2 b3) (neg2 b33) b73
  have b75 : v 75 := u6x0 (d17759 v h) b35 b76 (neg2 b33) b6 b73
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b19 : v 19 := u8x0 (d17719 v h) b162 b198 (neg2 b75) b6 (neg2 b74) (neg2 b69) b17
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b5 : ¬ v 5 := u6x1 (d17833 v h) (neg2 b19) b153 (neg2 b21) (neg2 b20) b189
  exact u3x3 (d8738 v h) b35 b5 (neg2 b19)

theorem d18103 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b76 : v 76 := u5x0 (d18102 v h) b189 b17 (neg2 b3) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b35 : ¬ v 35 := u5x0 (d18101 v h) b189 b17 (neg2 b3) b18
  have b41 : ¬ v 41 := u5x0 (d18096 v h) b189 b17 (neg2 b3) b18
  have b33 : v 33 := u5x0 (d18080 v h) b189 b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b77 : ¬ v 77 := u11x0 (d18090 v h) (neg2 b83) b193 b157 b229 (neg2 b101) b35 (neg2 b33) b6 (neg2 b3) b18
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b19 : v 19 := u8x0 (d17999 v h) b161 b197 (neg2 b69) (neg2 b74) (neg2 b76) b6 b17
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  exact u6x6 (d17833 v h) (neg2 b19) (neg2 b5) b153 (neg2 b21) (neg2 b20) b189

theorem d18104 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u5x0 (d18080 v h) b189 b17 (neg2 b3) b18
  have b41 : ¬ v 41 := u5x0 (d18096 v h) b189 b17 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b35 : ¬ v 35 := u5x0 (d18101 v h) b189 b17 (neg2 b3) b18
  have b76 : v 76 := u5x0 (d18102 v h) b189 b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b74 : ¬ v 74 := u5x0 (d18103 v h) b189 b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b153 : ¬ v 153 := u7x4 (d17580 v h) (neg2 b76) b151 b115 (neg2 b33) b17 b18
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b69 : ¬ v 69 := u11x1 (d18017 v h) b4 b35 b156 b228 b192 (neg2 b70) b193 b157 b229 b6
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b19 : ¬ v 19 := u6x0 (d18020 v h) (neg2 b22) (neg2 b5) (neg2 b21) b153 b189
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d18105 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 46 ∨ ¬ v 43 ∨ ¬ v 110 ∨ v 25 ∨ ¬ v 27 ∨ ¬ v 106 ∨ ¬ v 74 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 189 ∨ v 79 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b188 : v 188 := u5x2 (d17219 v h) (neg2 b74) b17 b187 (neg2 b189)
  have b68 : ¬ v 68 := u2x0 (d16352 v h) (neg2 b188)
  have b80 : ¬ v 80 := u3x1 h.g28.c3685 (neg2 b188) b25
  have b66 : v 66 := u8x1 (d18024 v h) b68 b67 (neg2 b83) b25 (neg2 b27) (neg2 b35) b33
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b7 : v 7 := u3x2 h.g22.c3169 (neg2 b110) (neg2 b66)
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d18106 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 110 ∨ ¬ v 27 ∨ ¬ v 106 ∨ ¬ v 69 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 35 ∨ ¬ v 189 ∨ v 6 ∨ v 79 ∨ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : ¬ v 75 := u5x0 (d17777 v h) b33 (neg2 b189) (neg2 b74) b17
  have b25 : ¬ v 25 := u8x2 (d17778 v h) (neg2 b27) b75 b6 b76 (neg2 b69) b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b43 : v 43 := u7x0 (d16839 v h) b75 b6 b76 (neg2 b69) (neg2 b41) b73
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b115 : ¬ v 115 := u13x0 (d18105 v h) b46 (neg2 b43) (neg2 b110) b25 (neg2 b27) (neg2 b106) (neg2 b74) b33 (neg2 b35) (neg2 b189) b79 b17
  have b187 : v 187 := u6x1 (d17589 v h) (neg2 b74) b115 b33 (neg2 b189) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b67 : ¬ v 67 := u2x1 (d16348 v h) (neg2 b187)
  have b66 : v 66 := u7x1 (d18026 v h) b67 (neg2 b116) b25 (neg2 b27) (neg2 b35) b33
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b7 : v 7 := u3x2 h.g22.c3169 (neg2 b110) (neg2 b66)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d18107 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 41 ∨ ¬ v 110 ∨ ¬ v 74 ∨ v 33 ∨ ¬ v 189 ∨ v 6 ∨ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b188 : v 188 := u5x2 (d17219 v h) (neg2 b74) b17 b187 (neg2 b189)
  have b88 : v 88 := u10x0 (d18058 v h) b161 b87 (neg2 b110) (neg2 b69) (neg2 b106) b85 b6 b17 b18
  exact u3x3 h.g28.c3687 (neg2 b188) (neg2 b88) b41

theorem d18108 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 35 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b189 : v 189 := u4x0 (d18104 v h) b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b75 : ¬ v 75 := u5x0 (d17777 v h) b33 (neg2 b189) (neg2 b74) b17
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b27 : v 27 := u9x0 (d17927 v h) (neg2 b12) b75 b112 (neg2 b106) b76 b111 b73 (neg2 b3)
  have b25 : ¬ v 25 := u8x2 (d17778 v h) (neg2 b27) b75 b6 b76 (neg2 b69) b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b41 : ¬ v 41 := u14x0 (d18106 v h) (neg2 b110) (neg2 b27) (neg2 b106) (neg2 b69) (neg2 b74) b33 b76 (neg2 b35) (neg2 b189) b6 b79 b17 (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b115 : ¬ v 115 := u9x0 (d18107 v h) b41 (neg2 b110) (neg2 b74) b33 (neg2 b189) b6 b17 b18
  have b187 : v 187 := u6x1 (d17589 v h) (neg2 b74) b115 b33 (neg2 b189) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b87 : ¬ v 87 := u3x1 h.g28.c3679 (neg2 b187) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  exact u10x10 (d18058 v h) b88 b161 b87 (neg2 b110) (neg2 b69) (neg2 b106) b85 b6 b17 b18

theorem d18109 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 76 ∨ ¬ v 35 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b189 : v 189 := u4x0 (d18104 v h) b17 (neg2 b3) b18
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u7x0 (d18108 v h) b33 b76 (neg2 b35) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b25 : ¬ v 25 := u6x0 (d18037 v h) b74 b76 b6 b17 (neg2 b3)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b5 : v 5 := u15x0 (d18040 v h) (neg2 b27) b25 b160 b124 b196 (neg2 b70) (neg2 b14) b74 (neg2 b75) (neg2 b35) b76 b33 b79 b17
  have b80 : ¬ v 80 := u6x0 (d17590 v h) b187 b115 b25 b33 (neg2 b189)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  exact u2x2 h.g22.c3168 (neg2 b110) b78

theorem d18110 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 35 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u6x0 (d18109 v h) b76 (neg2 b35) b17 (neg2 b3) b18
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b189 : v 189 := u4x0 (d18104 v h) b17 (neg2 b3) b18
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b75 : v 75 := u7x1 (d16839 v h) b43 b6 b76 (neg2 b69) (neg2 b41) b73
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b188 : v 188 := u5x2 (d17219 v h) (neg2 b74) b17 b187 (neg2 b189)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b46 : ¬ v 46 := u12x0 (d17939 v h) b25 (neg2 b75) (neg2 b116) (neg2 b69) (neg2 b74) b76 (neg2 b41) b6 b79 b17 (neg2 b3)
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b87 : ¬ v 87 := u5x3 h.g18.c2270 b43 b73 b46 b76
  have b42 : ¬ v 42 := u4x1 h.g8.c701 (neg2 b41) (neg2 b49) (neg2 b50)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  exact u10x10 (d18058 v h) b88 b161 b87 (neg2 b110) (neg2 b69) (neg2 b106) b85 b6 b17 b18

theorem d18111 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 76 ∨ ¬ v 35 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b189 : v 189 := u4x0 (d18104 v h) b17 (neg2 b3) b18
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u6x0 (d18109 v h) b76 (neg2 b35) b17 (neg2 b3) b18
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b41 : ¬ v 41 := u7x0 (d18110 v h) (neg2 b74) b76 (neg2 b35) b17 (neg2 b3) b18
  have b75 : v 75 := u7x0 (d17768 v h) b41 b76 (neg2 b33) b6 b73 (neg2 b3)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b188 : v 188 := u5x2 (d17219 v h) (neg2 b74) b17 b187 (neg2 b189)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b80 : ¬ v 80 := u3x1 h.g28.c3685 (neg2 b188) b25
  have b88 : ¬ v 88 := u3x1 h.g28.c3687 (neg2 b188) b41
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b160 : ¬ v 160 := u6x0 (d18065 v h) b80 (neg2 b20) b77 (neg2 b106) b79
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b161 : v 161 := u10x1 (d17756 v h) b88 b156 b160 b6 (neg2 b74) b154 (neg2 b69) b17 b18
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b19 : v 19 := u7x0 (d17724 v h) (neg2 b163) (neg2 b75) b162 b6 (neg2 b74) (neg2 b69)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b37 : v 37 := u5x1 h.g16.c1898 b34 b70 b71 (neg2 b84)
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d18112 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 35 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b189 : v 189 := u4x0 (d18104 v h) b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u6x0 (d18109 v h) b76 (neg2 b35) b17 (neg2 b3) b18
  have b74 : ¬ v 74 := u6x0 (d18111 v h) b76 (neg2 b35) b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b70 : ¬ v 70 := u8x5 (d17605 v h) b76 (neg2 b33) b74 b6 (neg2 b189) b73 (neg2 b3)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  exact u2x2 (d12720 v h) b101 b70

theorem d18113 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b189 : v 189 := u4x0 (d18104 v h) b17 (neg2 b3) b18
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b76 : v 76 := u5x0 (d18112 v h) (neg2 b35) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b106 : v 106 := u7x0 (d17920 v h) (neg2 b33) (neg2 b189) b188 b116 b17 b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b187 : v 187 := u5x3 (d17219 v h) (neg2 b74) b17 b188 (neg2 b189)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b50 : v 50 := u3x2 h.g23.c3248 (neg2 b120) (neg2 b91)
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b4 : ¬ v 4 := u4x1 h.g3.c309 (neg2 b3) (neg2 b49) (neg2 b50)
  have b161 : ¬ v 161 := u3x0 h.g26.c3513 (neg2 b91) b51
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b162 : ¬ v 162 := u8x0 (d17749 v h) b34 (neg2 b35) b71 (neg2 b76) b6 b70 b18
  have b160 : v 160 := u6x5 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b43)
  have b40 : v 40 := u5x4 h.g16.c1902 b34 b37 b70 (neg2 b83)
  have b48 : v 48 := u5x4 h.g17.c2152 b41 b45 (neg2 b86) b67
  exact u4x4 h.g7.c634 (neg2 b35) (neg2 b40) (neg2 b43) (neg2 b48)

theorem d18114 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 57 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 74 ∨ v 33 ∨ ¬ v 189 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b188 : v 188 := u5x2 (d17219 v h) (neg2 b74) b17 b187 (neg2 b189)
  have b68 : ¬ v 68 := u2x0 (d16352 v h) (neg2 b188)
  have b96 : ¬ v 96 := u3x1 h.g28.c3688 (neg2 b188) b57
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  exact u5x5 (d16978 v h) b248 b315 (neg2 b78) b314 b313

theorem d18115 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 74 ∨ v 33 ∨ ¬ v 189 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b115 : ¬ v 115 := u9x0 (d18114 v h) b57 (neg2 b20) (neg2 b78) b25 (neg2 b74) b33 (neg2 b189) b17
  have b187 : v 187 := u6x1 (d17589 v h) (neg2 b74) b115 b33 (neg2 b189) b17
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b67 : ¬ v 67 := u2x1 (d16348 v h) (neg2 b187)
  have b95 : ¬ v 95 := u3x1 h.g28.c3680 (neg2 b187) b57
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  exact u5x5 (d16978 v h) b248 b315 (neg2 b78) b314 b313

theorem d18116 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 59 ∨ ¬ v 57 ∨ ¬ v 69 ∨ v 75 ∨ v 76 ∨ v 6 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : v 43 := u7x0 (d16839 v h) b75 b6 b76 (neg2 b69) (neg2 b41) b73
  exact u4x4 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b57) (neg2 b59)

theorem d18117 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b189 : v 189 := u4x0 (d18104 v h) b17 (neg2 b3) b18
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b35 : ¬ v 35 := u4x0 (d18113 v h) b17 (neg2 b3) b18
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b75 : ¬ v 75 := u5x0 (d17777 v h) b33 (neg2 b189) (neg2 b74) b17
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b27 : v 27 := u9x0 (d17927 v h) (neg2 b12) b75 b112 (neg2 b106) b76 b111 b73 (neg2 b3)
  have b25 : ¬ v 25 := u8x2 (d17778 v h) (neg2 b27) b75 b6 b76 (neg2 b69) b17 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b57 : v 57 := u8x0 (d18115 v h) (neg2 b20) (neg2 b78) b25 (neg2 b74) b33 (neg2 b189) b17
  have b59 : v 59 := u7x1 (d17677 v h) b75 (neg2 b57) b76 b6 b73 (neg2 b3)
  have b41 : ¬ v 41 := u8x0 (d18116 v h) (neg2 b59) (neg2 b57) (neg2 b69) b75 b76 b6 b73
  have b235 : v 235 := u4x1 (d8014 v h) b17 b41 (neg2 b189)
  have b115 : ¬ v 115 := u9x0 (d18107 v h) b41 (neg2 b110) (neg2 b74) b33 (neg2 b189) b6 b17 b18
  have b84 : ¬ v 84 := u5x2 (d17087 v h) b35 (neg2 b235) b374 b373
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d18118 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 76 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b35 : ¬ v 35 := u4x0 (d18113 v h) b17 (neg2 b3) b18
  have b189 : v 189 := u4x0 (d18104 v h) b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b74 : ¬ v 74 := u6x0 (d18117 v h) b33 b76 b17 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b83 : ¬ v 83 := u5x3 h.g16.c1927 b35 b73 b74 b76
  have b25 : ¬ v 25 := u6x0 (d18037 v h) b74 b76 b6 b17 (neg2 b3)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b80 : ¬ v 80 := u6x0 (d17590 v h) b187 b115 b25 b33 (neg2 b189)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b36 : ¬ v 36 := u4x2 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b39)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  exact u3x3 h.g28.c3686 (neg2 b188) (neg2 b84) b33

theorem d18119 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b35 : ¬ v 35 := u4x0 (d18113 v h) b17 (neg2 b3) b18
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b189 : v 189 := u4x0 (d18104 v h) b17 (neg2 b3) b18
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b79 : ¬ v 79 := u4x0 (d17782 v h) b17 b18 (neg2 b3)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : v 33 := u5x0 (d18118 v h) b76 b17 (neg2 b3) b18
  have b25 : ¬ v 25 := u4x3 (d11400 v h) b76 b73 (neg2 b33)
  have b74 : v 74 := u7x4 (d14814 v h) b76 b6 b35 (neg2 b3) (neg2 b33) b73
  have b75 : v 75 := u6x0 (d17759 v h) b35 b76 (neg2 b33) b6 b73
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b188 : v 188 := u5x2 (d17219 v h) (neg2 b74) b17 b187 (neg2 b189)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b80 : ¬ v 80 := u3x1 h.g28.c3685 (neg2 b188) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b160 : ¬ v 160 := u6x0 (d18065 v h) b80 (neg2 b20) b77 (neg2 b106) b79
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b4 : ¬ v 4 := u4x1 h.g3.c309 (neg2 b3) (neg2 b49) (neg2 b50)
  have b19 : v 19 := u8x0 (d17719 v h) b162 b198 (neg2 b75) b6 (neg2 b74) (neg2 b69) b17
  have b161 : v 161 := u6x3 (d17171 v h) b6 (neg2 b69) (neg2 b163) b162 b160
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  exact u5x5 h.g14.c1653 b26 b29 b70 b71 b72

theorem d18120 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b6 : ¬ v 6 := u4x0 (d17921 v h) b17 b18 (neg2 b3)
  have b189 : v 189 := u4x0 (d18104 v h) b17 (neg2 b3) b18
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b35 : ¬ v 35 := u4x0 (d18113 v h) b17 (neg2 b3) b18
  have b76 : v 76 := u4x0 (d18119 v h) b17 (neg2 b3) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b106 : v 106 := u7x0 (d17920 v h) (neg2 b33) (neg2 b189) b188 b116 b17 b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b187 : v 187 := u5x3 (d17219 v h) (neg2 b74) b17 b188 (neg2 b189)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u4x0 (d17772 v h) (neg2 b33) (neg2 b101) (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b50 : v 50 := u3x2 h.g23.c3248 (neg2 b120) (neg2 b91)
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b4 : ¬ v 4 := u4x1 h.g3.c309 (neg2 b3) (neg2 b49) (neg2 b50)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  exact u12x12 (d17747 v h) b34 b35 b190 b226 (neg2 b83) b193 b157 b229 b6 (neg2 b74) b154 b18

theorem d18121 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 41 ∨ v 75 ∨ ¬ v 6 ∨ v 73 ∨ v 76 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  exact u5x5 h.g14.c1698 b27 b73 b30 b75 b76

theorem d18122 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 75 ∨ ¬ v 115 ∨ ¬ v 35 ∨ ¬ v 6 ∨ v 112 ∨ ¬ v 106 ∨ v 73 ∨ ¬ v 69 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b25 : ¬ v 25 := u7x0 (d18121 v h) (neg2 b41) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b80 : v 80 := u5x4 h.g11.c1210 b8 b77 b12 b79
  have b16 : v 16 := u5x4 h.g11.c1239 b8 (neg2 b69) b12 b79
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b5 : ¬ v 5 := u6x2 (d17710 v h) (neg2 b29) (neg2 b35) (neg2 b27) b153 b189
  have b66 : v 66 := u5x2 h.g15.c1818 b33 b37 b67 b40
  exact u3x3 h.g22.c3136 (neg2 b106) (neg2 b66) b5

theorem d18123 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 78 ∨ v 27 ∨ ¬ v 25 ∨ v 75 ∨ ¬ v 83 ∨ ¬ v 35 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 101 ∨ v 76 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b5 : v 5 := u7x6 (d15558 v h) b76 b75 (neg2 b26) (neg2 b77) (neg2 b2) b27
  have b111 : v 111 := u5x4 (d17898 v h) b110 (neg2 b5) (neg2 b101) (neg2 b6)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b80 : ¬ v 80 := u7x2 (d15025 v h) (neg2 b79) (neg2 b77) b27 b19 (neg2 b25) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d18124 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 5 ∨ ¬ v 79 ∨ v 27 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  exact u7x7 (d15602 v h) (neg2 b79) b198 b234 b162 b27 b19 b5

theorem d18125 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 79 ∨ v 49 ∨ v 57 ∨ v 27 ∨ v 41 ∨ v 67 ∨ ¬ v 35 ∨ v 19 ∨ ¬ v 106 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b68 : ¬ v 68 := u5x0 (d18124 v h) b5 (neg2 b79) b27 b19
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b44 : ¬ v 44 := u4x2 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b45)
  have b59 : ¬ v 59 := u4x2 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b61)
  have b60 : ¬ v 60 := u4x2 h.g8.c691 (neg2 b36) (neg2 b37) (neg2 b61)
  have b51 : ¬ v 51 := u4x2 h.g7.c659 (neg2 b35) (neg2 b37) (neg2 b53)
  have b132 : v 132 := u5x1 h.g37.c4798 b27 b43 b51 b59
  have b52 : ¬ v 52 := u4x2 h.g7.c663 (neg2 b36) (neg2 b37) (neg2 b53)
  exact u5x5 h.g38.c4988 b8 (neg2 b132) b44 b52 b60

theorem d18126 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 41 ∨ v 75 ∨ ¬ v 115 ∨ ¬ v 35 ∨ v 196 ∨ v 160 ∨ ¬ v 6 ∨ ¬ v 101 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b49 : ¬ v 49 := u8x0 (d16756 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b77 : ¬ v 77 := u12x0 (d18123 v h) b78 b27 (neg2 b25) b75 (neg2 b83) (neg2 b35) b19 (neg2 b6) (neg2 b101) b76 (neg2 b17)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b5 : v 5 := u13x0 (d18125 v h) b8 (neg2 b36) (neg2 b79) b49 b57 b27 b41 b67 (neg2 b35) b19 (neg2 b106) b33
  have b80 : v 80 := u6x0 (d12346 v h) b77 (neg2 b5) (neg2 b6) (neg2 b35) b78
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  exact u5x5 h.g35.c4501 b18 b34 b163 b199 b235

theorem d18127 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 115 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u15x0 (d18122 v h) b75 (neg2 b115) (neg2 b35) (neg2 b6) b112 (neg2 b106) b73 (neg2 b69) (neg2 b74) b33 b76 b189 (neg2 b17) (neg2 b3)
  have b25 : ¬ v 25 := u13x0 (d18126 v h) b41 b75 (neg2 b115) (neg2 b35) b196 b160 (neg2 b6) (neg2 b101) b33 b76 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b12 : ¬ v 12 := u8x0 (d17823 v h) b41 b75 b25 (neg2 b6) b76 b73 (neg2 b3)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b80 : v 80 := u5x4 h.g11.c1210 b8 b77 b12 b79
  have b16 : v 16 := u5x4 h.g11.c1239 b8 (neg2 b69) b12 b79
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b5 : ¬ v 5 := u6x2 (d17710 v h) (neg2 b29) (neg2 b35) (neg2 b27) b153 b189
  have b66 : v 66 := u5x2 h.g15.c1818 b33 b37 b67 b40
  exact u3x3 h.g22.c3136 (neg2 b106) (neg2 b66) b5

theorem d18128 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 77 ∨ v 43 ∨ ¬ v 41 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b46 : ¬ v 46 := u7x0 (d15139 v h) (neg2 b79) b27 (neg2 b77) (neg2 b41) (neg2 b25) (neg2 b17)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b87 : ¬ v 87 := u5x3 h.g18.c2270 b43 b73 b46 b76
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b72 : ¬ v 72 := u6x4 (d13553 v h) b12 b174 b246 b210 b11
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b71 : ¬ v 71 := u6x3 (d14517 v h) (neg2 b88) (neg2 b69) b176 b46 b12
  have b45 : v 45 := u5x1 h.g18.c2241 b42 b46 b71 (neg2 b88)
  exact u4x4 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41) (neg2 b45)

theorem d18129 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b79 : ¬ v 79 := u11x0 (d18128 v h) (neg2 b77) b43 (neg2 b41) b27 (neg2 b25) (neg2 b75) (neg2 b74) b76 (neg2 b3) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b5 : ¬ v 5 := u5x1 (d17898 v h) b110 (neg2 b101) (neg2 b6) b111
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b80 : v 80 := u7x3 (d15557 v h) (neg2 b41) b79 b78 (neg2 b8) (neg2 b3) (neg2 b17)
  have b199 : v 199 := u8x0 (d15897 v h) b44 (neg2 b7) (neg2 b2) b42 b127 b20 b18
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  exact u5x5 (d17224 v h) b5 b196 (neg2 b199) b198 b197

theorem d18130 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 75 ∨ ¬ v 83 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b77 : ¬ v 77 := u9x0 (d18129 v h) (neg2 b41) (neg2 b25) (neg2 b75) (neg2 b6) (neg2 b74) b76 (neg2 b3) b18
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b14 : ¬ v 14 := u8x1 (d16758 v h) (neg2 b41) (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b80 : v 80 := u8x2 (d15469 v h) (neg2 b41) (neg2 b20) b78 b8 b77 (neg2 b3) (neg2 b17)
  have b5 : ¬ v 5 := u12x9 (d15045 v h) b78 (neg2 b74) b14 b44 b77 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  exact u7x7 (d15602 v h) (neg2 b79) b198 b234 b162 b27 b19 b5

theorem d18131 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 68 ∨ ¬ v 30 ∨ ¬ v 77 ∨ v 87 ∨ v 41 ∨ v 27 ∨ v 233 ∨ v 197 ∨ v 67 ∨ ¬ v 35 ∨ v 196 ∨ ¬ v 101 ∨ v 33 ∨ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b13 : v 13 := u4x3 (d7895 v h) b76 b11 b5
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b43 : ¬ v 43 := u4x2 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b45)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b42 : v 42 := u11x1 (d17835 v h) (neg2 b88) b43 b196 b233 b197 b127 (neg2 b26) (neg2 b77) b27 b18
  have b46 : ¬ v 46 := u4x3 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d18132 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 77 ∨ v 87 ∨ v 41 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 75 ∨ v 67 ∨ ¬ v 83 ∨ ¬ v 35 ∨ v 196 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 101 ∨ v 33 ∨ v 76 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b80 : ¬ v 80 := u7x2 (d15025 v h) (neg2 b79) (neg2 b77) b27 b19 (neg2 b25) (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b68 : ¬ v 68 := u4x1 (d14308 v h) b22 b11 (neg2 b75)
  have b5 : v 5 := u16x0 (d18131 v h) b68 (neg2 b30) (neg2 b77) b87 b41 b27 b233 b197 b67 (neg2 b35) b196 (neg2 b101) b33 b76 b18
  have b111 : v 111 := u5x4 (d17898 v h) b110 (neg2 b5) (neg2 b101) (neg2 b6)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d18133 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 20 ∨ v 36 ∨ v 127 ∨ ¬ v 7 ∨ ¬ v 77 ∨ v 87 ∨ v 85 ∨ v 27 ∨ v 233 ∨ v 197 ∨ v 196 ∨ ¬ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b42 : v 42 := u11x1 (d17835 v h) (neg2 b88) b43 b196 b233 b197 b127 (neg2 b26) (neg2 b77) b27 b18
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  exact u5x5 h.g39.c5088 b20 b36 b44 b199 b235

theorem d18134 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 44 ∨ ¬ v 43 ∨ v 36 ∨ v 79 ∨ v 78 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : v 37 := u5x1 h.g17.c2059 b36 b78 b79 b80
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  exact u5x5 h.g18.c2384 b44 b45 b78 b79 b80

theorem d18135 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 87 ∨ v 41 ∨ ¬ v 25 ∨ ¬ v 75 ∨ v 67 ∨ ¬ v 83 ∨ ¬ v 35 ∨ v 196 ∨ ¬ v 6 ∨ ¬ v 101 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b79 : ¬ v 79 := u18x0 (d18132 v h) (neg2 b77) b87 b41 b27 (neg2 b25) (neg2 b75) b67 (neg2 b83) (neg2 b35) b196 b19 (neg2 b6) (neg2 b101) b33 b76 (neg2 b17) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b5 : ¬ v 5 := u5x1 (d17898 v h) b110 (neg2 b101) (neg2 b6) b111
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b43 : v 43 := u14x0 (d18133 v h) b20 b36 b127 (neg2 b7) (neg2 b77) b87 b85 b27 b233 b197 b196 (neg2 b101) b18
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b80 : v 80 := u7x0 (d18134 v h) b44 (neg2 b43) b36 b79 b78 (neg2 b35)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  exact u5x5 h.g39.c5034 b20 b127 b44 b199 b235

theorem d18136 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 176 ∨ v 210 ∨ v 246 ∨ v 138 ∨ v 12 ∨ ¬ v 69 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inl z))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b248 : ¬ v 248 := u5x2 (d17298 v h) b12 (neg2 b69) b246 b247
  have b212 : ¬ v 212 := u5x2 (d17251 v h) b12 (neg2 b69) b211 b210
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d18137 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 37 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 83 ∨ v 19 ∨ ¬ v 106 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b68 : ¬ v 68 := u5x0 (d18124 v h) b5 (neg2 b79) b27 b19
  exact u5x5 h.g15.c1819 b33 b37 b66 (neg2 b83) b68

theorem d18138 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 75 ∨ ¬ v 115 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b41 : ¬ v 41 := u10x0 (d18130 v h) (neg2 b25) (neg2 b75) (neg2 b83) (neg2 b35) (neg2 b6) (neg2 b74) b76 (neg2 b3) b18
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b77 : ¬ v 77 := u15x0 (d18135 v h) b87 b41 (neg2 b25) (neg2 b75) b67 (neg2 b83) (neg2 b35) b196 (neg2 b6) (neg2 b101) b33 b76 (neg2 b3) b18
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b72 : ¬ v 72 := u8x0 (d18136 v h) b176 b210 b246 b138 b12 (neg2 b69) b81
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b5 : v 5 := u8x0 (d18137 v h) b37 (neg2 b79) b27 (neg2 b83) b19 (neg2 b106) b33
  have b80 : v 80 := u6x0 (d12346 v h) b77 (neg2 b5) (neg2 b6) (neg2 b35) b78
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b135 : ¬ v 135 := u3x0 h.g24.c3345 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b82 : ¬ v 82 := u5x2 h.g16.c1906 b34 b37 b71 b72
  have b70 : v 70 := u5x2 h.g16.c1900 b34 b37 (neg2 b83) b72
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d18141 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 27 ∨ v 197 ∨ v 161 ∨ v 67 ∨ ¬ v 35 ∨ v 196 ∨ v 160 ∨ ¬ v 6 ∨ ¬ v 106 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b68 : v 68 := u7x1 (d17793 v h) b67 (neg2 b35) b66 (neg2 b27) (neg2 b6) (neg2 b3)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b163 : ¬ v 163 := u5x1 (d17168 v h) b5 b161 b162 b160
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d18142 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b75 : v 75 := u10x0 (d18127 v h) (neg2 b115) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b25 : ¬ v 25 := u10x0 (d18138 v h) (neg2 b75) (neg2 b115) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b5 : v 5 := u11x0 (d18141 v h) (neg2 b27) b197 b161 b67 (neg2 b35) b196 b160 (neg2 b6) (neg2 b106) (neg2 b3)
  have b153 : v 153 := u8x0 (d17795 v h) b67 (neg2 b35) (neg2 b5) (neg2 b78) b25 (neg2 b27) b189
  have b152 : v 152 := u5x3 (d17164 v h) b25 (neg2 b78) (neg2 b153) b151
  have b68 : ¬ v 68 := u2x0 (d16341 v h) (neg2 b152)
  have b80 : ¬ v 80 := u3x1 h.g25.c3453 (neg2 b152) b25
  have b66 : v 66 := u7x3 (d17793 v h) b67 b68 (neg2 b35) (neg2 b27) (neg2 b6) (neg2 b3)
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b12 : v 12 := u5x2 h.g11.c1210 b8 b77 b79 b80
  have b7 : v 7 := u3x2 h.g22.c3169 (neg2 b110) (neg2 b66)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  exact u5x5 h.g17.c2080 b36 b37 b38 (neg2 b83) b80

theorem d18143 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 79 ∨ v 5 ∨ v 27 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  exact u7x7 (d15602 v h) (neg2 b79) b198 b234 b162 b27 b19 b5

theorem d18144 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 46 ∨ v 68 ∨ v 66 ∨ v 49 ∨ v 41 ∨ v 75 ∨ ¬ v 35 ∨ v 73 ∨ v 33 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b51 : ¬ v 51 := u4x2 h.g7.c659 (neg2 b35) (neg2 b37) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g8.c723 (neg2 b45) (neg2 b46) (neg2 b53)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d18145 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 5 ∨ ¬ v 25 ∨ v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b80 : ¬ v 80 := u5x0 (d18143 v h) (neg2 b79) b5 b27 b19
  have b68 : ¬ v 68 := u5x0 (d18124 v h) b5 (neg2 b79) b27 b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b49 : ¬ v 49 := u8x0 (d16756 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b41 : ¬ v 41 := u7x1 (d18121 v h) (neg2 b25) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b8 : v 8 := u9x4 (d15072 v h) (neg2 b74) b20 b80 b77 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b43 : ¬ v 43 := u8x0 (d12472 v h) (neg2 b8) (neg2 b39) (neg2 b35) (neg2 b6) b78 b80 b77
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b67 : v 67 := u11x0 (d18144 v h) (neg2 b46) b68 b66 b49 b41 b75 (neg2 b35) b73 b33 b76
  have b7 : v 7 := u3x2 h.g22.c3177 (neg2 b111) (neg2 b67)
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b199 : v 199 := u8x0 (d15897 v h) b44 (neg2 b7) (neg2 b2) b42 b127 b20 b18
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b198 : v 198 := u5x3 (d17224 v h) b5 b196 (neg2 b199) b197
  exact u3x3 h.g29.c3753 (neg2 b198) (neg2 b88) b43

theorem d18146 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 25 ∨ v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b49 : ¬ v 49 := u8x0 (d16756 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b41 : ¬ v 41 := u7x1 (d18121 v h) (neg2 b25) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b68 : ¬ v 68 := u5x0 (d18124 v h) b5 (neg2 b79) b27 b19
  have b80 : ¬ v 80 := u5x0 (d18143 v h) (neg2 b79) b5 b27 b19
  have b20 : v 20 := u11x0 (d18145 v h) b5 (neg2 b25) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 (neg2 b3) b18
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b39 : ¬ v 39 := u4x3 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35)
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b67 : v 67 := u13x8 (d18125 v h) b5 b8 (neg2 b36) (neg2 b79) b49 b57 b27 b41 (neg2 b35) b19 (neg2 b106) b33
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b21 : ¬ v 21 := u4x1 h.g5.c411 (neg2 b20) (neg2 b36) (neg2 b37)
  have b7 : v 7 := u3x2 h.g22.c3177 (neg2 b111) (neg2 b67)
  have b72 : v 72 := u5x4 h.g12.c1418 b18 b21 (neg2 b74) b71
  have b9 : ¬ v 9 := u4x1 h.g1.c103 (neg2 b7) (neg2 b36) (neg2 b37)
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b171 : ¬ v 171 := u3x0 h.g27.c3575 (neg2 b72) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b208 : ¬ v 208 := u5x2 (d17245 v h) (neg2 b74) b21 b207 b206
  have b275 : v 275 := u7x1 (d16502 v h) b170 b243 b171 b21 b242 (neg2 b74)
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d18147 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 77 ∨ ¬ v 25 ∨ v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b83 : ¬ v 83 := u12x5 (d18123 v h) (neg2 b77) b78 b27 (neg2 b25) b75 (neg2 b35) b19 (neg2 b6) (neg2 b101) b76 (neg2 b17)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b5 : v 5 := u10x0 (d18146 v h) (neg2 b25) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 (neg2 b3) b18
  have b111 : v 111 := u5x4 (d17898 v h) b110 (neg2 b5) (neg2 b101) (neg2 b6)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b49 : ¬ v 49 := u8x0 (d16756 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b41 : ¬ v 41 := u7x1 (d18121 v h) (neg2 b25) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b115 : ¬ v 115 := u9x0 (d18142 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b153 : v 153 := u5x2 h.g42.c5802 b13 b39 b189 b225
  have b84 : ¬ v 84 := u6x0 (d11343 v h) b250 b214 b178 b13 b39
  have b47 : v 47 := u5x2 h.g43.c5820 b13 b39 b189 b225
  have b68 : ¬ v 68 := u4x0 (d13174 v h) b23 b13 (neg2 b74)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b82 : v 82 := u4x1 h.g15.c1761 b81 b83 b84
  have b43 : ¬ v 43 := u4x2 h.g3.c297 (neg2 b6) (neg2 b14) (neg2 b47)
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b42 : ¬ v 42 := u4x2 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b46)
  have b67 : v 67 := u11x0 (d18144 v h) (neg2 b46) b68 b66 b49 b41 b75 (neg2 b35) b73 b33 b76
  have b88 : ¬ v 88 := u11x0 (d17835 v h) b42 b43 b196 b233 b197 b127 (neg2 b26) (neg2 b77) b27 b18
  have b151 : ¬ v 151 := u2x0 (d16340 v h) (neg2 b67)
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  exact u5x5 (d17167 v h) b33 (neg2 b82) (neg2 b153) b152 b151

theorem d18148 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 237 ∨ v 201 ∨ v 43 ∨ v 238 ∨ v 202 ∨ v 7 ∨ v 28 ∨ ¬ v 77 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b203 : ¬ v 203 := u3x0 h.g29.c3781 (neg2 b68) b7
  have b239 : ¬ v 239 := u3x0 h.g32.c4013 (neg2 b68) b7
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  exact u5x5 h.g37.c4790 b27 b132 b43 b204 b240

theorem d18149 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 43 ∨ v 67 ∨ v 238 ∨ v 202 ∨ v 7 ∨ v 28 ∨ v 36 ∨ ¬ v 77 ∨ v 49 ∨ v 41 ∨ v 27 ∨ v 75 ∨ v 115 ∨ ¬ v 35 ∨ v 73 ∨ ¬ v 74 ∨ v 33 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b68 : ¬ v 68 := u10x0 (d18148 v h) b237 b201 b43 b238 b202 b7 b28 (neg2 b77) b27
  have b66 : v 66 := u11x3 (d18144 v h) b67 (neg2 b46) b68 b49 b41 b75 (neg2 b35) b73 b33 b76
  have b116 : v 116 := u3x1 (d16321 v h) (neg2 b66) b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  exact u5x5 h.g37.c4790 b27 b132 b43 b204 b240

theorem d18150 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 25 ∨ v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b5 : v 5 := u10x0 (d18146 v h) (neg2 b25) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 (neg2 b3) b18
  have b111 : v 111 := u5x4 (d17898 v h) b110 (neg2 b5) (neg2 b101) (neg2 b6)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b49 : ¬ v 49 := u8x0 (d16756 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b41 : ¬ v 41 := u7x1 (d18121 v h) (neg2 b25) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b115 : ¬ v 115 := u9x0 (d18142 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b80 : ¬ v 80 := u7x2 (d15025 v h) (neg2 b79) (neg2 b77) b27 b19 (neg2 b25) (neg2 b17)
  have b14 : ¬ v 14 := u12x0 (d18147 v h) (neg2 b77) (neg2 b25) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b8 : v 8 := u5x0 h.g11.c1225 (neg2 b69) b78 b14 b80
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b67 : ¬ v 67 := u3x1 h.g22.c3177 (neg2 b111) b7
  have b44 : v 44 := u5x2 h.g38.c4926 b7 b36 b189 b225
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b20 : v 20 := u19x0 (d18149 v h) b43 b67 b238 b202 b7 b28 b36 (neg2 b77) b49 b41 b27 b75 b115 (neg2 b35) b73 (neg2 b74) b33 b76
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d18151 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  have b41 : ¬ v 41 := u7x1 (d18121 v h) (neg2 b25) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b49 : ¬ v 49 := u8x0 (d16756 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b5 : v 5 := u10x0 (d18146 v h) (neg2 b25) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 (neg2 b3) b18
  have b111 : v 111 := u5x4 (d17898 v h) b110 (neg2 b5) (neg2 b101) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b77 : ¬ v 77 := u11x0 (d18150 v h) (neg2 b25) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b80 : v 80 := u6x0 (d12346 v h) b77 (neg2 b5) (neg2 b6) (neg2 b35) b78
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  exact u5x5 h.g35.c4501 b18 b34 b163 b199 b235

theorem d18152 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ v 57 ∨ ¬ v 27 ∨ v 25 ∨ v 75 ∨ v 115 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 101 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  exact u19x19 (d17621 v h) (neg2 b35) b75 b234 b229 b93 b80 b68 b153 (neg2 b27) b76 b33 (neg2 b6) b189 (neg2 b106) (neg2 b2) (neg2 b79) b73 (neg2 b3) b18

theorem d18153 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 78 ∨ ¬ v 41 ∨ v 77 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : ¬ v 8 := u7x3 (d15478 v h) (neg2 b41) b80 b78 b77 (neg2 b3) (neg2 b17)
  have b20 : ¬ v 20 := u8x1 (d15469 v h) (neg2 b41) b80 b78 b8 b77 (neg2 b3) (neg2 b17)
  exact u9x9 (d15467 v h) b80 b20 b78 (neg2 b74) (neg2 b69) b8 b77 (neg2 b3) (neg2 b17)

theorem d18154 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 41 ∨ v 66 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b25 : ¬ v 25 := u10x0 (d18151 v h) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u9x0 (d18142 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b78 : ¬ v 78 := u15x0 (d18152 v h) (neg2 b79) b57 (neg2 b27) b25 b75 b115 (neg2 b35) (neg2 b6) (neg2 b101) b33 b76 b189 (neg2 b3) b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u8x0 (d18153 v h) b78 (neg2 b41) b77 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b29 : v 29 := u6x2 (d12995 v h) b25 b110 (neg2 b80) b112 b66
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  exact u8x8 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18

theorem d18155 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 66 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : ¬ v 25 := u10x0 (d18151 v h) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u9x0 (d18142 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b79 : ¬ v 79 := u13x0 (d18154 v h) (neg2 b41) b66 (neg2 b27) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  exact u5x5 h.g11.c1210 b8 b77 b12 b79 b80

theorem d18156 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ v 41 ∨ v 5 ∨ ¬ v 27 ∨ v 25 ∨ v 75 ∨ v 115 ∨ ¬ v 35 ∨ v 196 ∨ v 160 ∨ ¬ v 6 ∨ ¬ v 101 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b57 : v 57 := u15x2 (d18152 v h) (neg2 b78) (neg2 b79) (neg2 b27) b25 b75 b115 (neg2 b35) (neg2 b6) (neg2 b101) b33 b76 b189 (neg2 b3) b18
  have b67 : v 67 := u7x0 (d18026 v h) b66 (neg2 b116) b25 (neg2 b27) (neg2 b35) b33
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b49 : ¬ v 49 := u7x0 (d16681 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b163 : ¬ v 163 := u5x1 (d17168 v h) b5 b161 b162 b160
  have b58 : ¬ v 58 := u4x2 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b62)
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b199 : v 199 := u5x3 h.g35.c4449 b18 b127 b163 b58
  exact u5x5 (d17224 v h) b5 b196 (neg2 b199) b198 b197

theorem d18157 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 80 ∨ v 78 ∨ v 41 ∨ v 25 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u9x1 (d15467 v h) b80 b78 (neg2 b74) (neg2 b69) b8 b77 (neg2 b3) (neg2 b17)
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b49 : ¬ v 49 := u8x0 (d15510 v h) (neg2 b14) b77 (neg2 b20) b80 b78 (neg2 b3) (neg2 b17)
  have b57 : v 57 := u4x1 (d8046 v h) b25 b41 b49
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d18158 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 78 ∨ v 41 ∨ v 25 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u9x0 (d18157 v h) b80 b78 b41 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b49 : ¬ v 49 := u7x0 (d15564 v h) b77 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b57 : v 57 := u4x1 (d8046 v h) b25 b41 b49
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d18159 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 5 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b41 : ¬ v 41 := u12x0 (d18155 v h) b66 (neg2 b27) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b25 : ¬ v 25 := u10x0 (d18151 v h) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b115 : ¬ v 115 := u9x0 (d18142 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b78 : ¬ v 78 := u18x0 (d18156 v h) (neg2 b79) b41 b5 (neg2 b27) b25 b75 b115 (neg2 b35) b196 b160 (neg2 b6) (neg2 b101) b33 b76 b189 (neg2 b3) b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u8x0 (d18158 v h) b78 b41 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b29 : v 29 := u6x2 (d12995 v h) b25 b110 (neg2 b80) b112 b66
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  exact u8x8 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18

theorem d18160 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : ¬ v 25 := u10x0 (d18151 v h) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u9x0 (d18142 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b41 : ¬ v 41 := u12x0 (d18155 v h) b66 (neg2 b27) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b12 : ¬ v 12 := u8x0 (d17823 v h) b41 b75 b25 (neg2 b6) b76 b73 (neg2 b3)
  have b79 : ¬ v 79 := u12x0 (d18159 v h) b5 (neg2 b27) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  exact u5x5 h.g11.c1210 b8 b77 b12 b79 b80

theorem d18161 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : v 5 := u11x0 (d18160 v h) (neg2 b27) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b25 : ¬ v 25 := u10x0 (d18151 v h) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u9x0 (d18142 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b66 : v 66 := u12x1 (d18155 v h) (neg2 b41) (neg2 b27) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b116 : v 116 := u3x1 (d16321 v h) (neg2 b66) b115
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b78 : v 78 := u6x5 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) (neg2 b35)
  have b79 : ¬ v 79 := u15x1 (d18152 v h) (neg2 b78) b57 (neg2 b27) b25 b75 b115 (neg2 b35) (neg2 b6) (neg2 b101) b33 b76 b189 (neg2 b3) b18
  have b8 : ¬ v 8 := u7x3 (d15480 v h) (neg2 b41) b80 b79 b77 (neg2 b3) (neg2 b17)
  exact u5x5 h.g11.c1210 b8 b77 b12 b79 b80

theorem d18162 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 5 ∨ ¬ v 27 ∨ v 25 ∨ v 115 ∨ ¬ v 35 ∨ ¬ v 6 ∨ v 154 ∨ ¬ v 74 ∨ v 33 ∨ v 189 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b153 : v 153 := u16x4 (d17830 v h) (neg2 b35) (neg2 b5) b68 (neg2 b84) b156 b228 b192 (neg2 b78) b25 (neg2 b27) b154 (neg2 b74) (neg2 b6) b189 b18
  exact u5x5 (d17164 v h) b25 (neg2 b78) (neg2 b153) b152 b151

theorem d18163 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 41 ∨ ¬ v 5 ∨ ¬ v 27 ∨ v 25 ∨ v 115 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b78 : ¬ v 78 := u13x0 (d18162 v h) (neg2 b79) (neg2 b5) (neg2 b27) b25 b115 (neg2 b35) (neg2 b6) b154 (neg2 b74) b33 b189 b18
  have b80 : v 80 := u8x0 (d18158 v h) b78 b41 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b70 : ¬ v 70 := u7x2 (d15391 v h) b4 (neg2 b80) b118 (neg2 b79) b26 b154
  have b29 : ¬ v 29 := u6x0 (d17710 v h) (neg2 b35) (neg2 b5) (neg2 b27) b153 b189
  exact u5x5 h.g14.c1657 b26 b29 b70 (neg2 b79) (neg2 b80)

theorem d18164 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : ¬ v 25 := u10x0 (d18151 v h) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u9x0 (d18142 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b5 : v 5 := u11x0 (d18160 v h) (neg2 b27) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b41 : ¬ v 41 := u11x0 (d18161 v h) (neg2 b27) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b12 : ¬ v 12 := u8x0 (d17823 v h) b41 b75 b25 (neg2 b6) b76 b73 (neg2 b3)
  have b79 : ¬ v 79 := u13x0 (d18163 v h) b41 (neg2 b5) (neg2 b27) b25 b115 (neg2 b35) (neg2 b6) (neg2 b74) b33 b189 (neg2 b3) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  exact u5x5 h.g11.c1210 b8 b77 b12 b79 b80

theorem d18165 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 78 ∨ v 25 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : ¬ v 41 := u8x2 (d18153 v h) b80 b78 b77 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  exact u8x8 (d18158 v h) b80 b78 b41 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)

theorem d18166 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 41 ∨ v 75 ∨ ¬ v 6 ∨ v 73 ∨ v 76 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d18167 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 29 ∨ v 127 ∨ v 234 ∨ v 198 ∨ ¬ v 80 ∨ v 233 ∨ v 197 ∨ ¬ v 79 ∨ ¬ v 30 ∨ v 25 ∨ v 75 ∨ v 196 ∨ ¬ v 6 ∨ ¬ v 106 ∨ v 73 ∨ ¬ v 69 ∨ v 76 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b45 : ¬ v 45 := u4x2 h.g6.c555 (neg2 b29) (neg2 b30) (neg2 b46)
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b49 : ¬ v 49 := u7x0 (d18166 v h) (neg2 b41) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b21 : v 21 := u5x0 h.g40.c5278 b127 b45 b199 b235
  have b20 : v 20 := u5x0 h.g39.c5025 b127 (neg2 b168) b199 b235
  have b28 : ¬ v 28 := u4x2 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b29)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b8 : v 8 := u6x0 (d17181 v h) (neg2 b69) (neg2 b168) b167 b165 b166
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d18168 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b115 : ¬ v 115 := u9x0 (d18142 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b25 : ¬ v 25 := u10x0 (d18151 v h) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : ¬ v 27 := u10x0 (d18164 v h) b75 (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b5 : v 5 := u5x2 (d18143 v h) (neg2 b80) (neg2 b79) b27 b19
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b29 : v 29 := u6x2 (d12995 v h) b25 b110 (neg2 b80) b112 b66
  have b41 : ¬ v 41 := u20x0 (d18167 v h) (neg2 b29) b127 b234 b198 (neg2 b80) b233 b197 (neg2 b79) (neg2 b30) b25 b75 b196 (neg2 b6) (neg2 b106) b73 (neg2 b69) b76 (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b50 : v 50 := u3x2 h.g22.c3100 (neg2 b101) (neg2 b89)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  have b26 : ¬ v 26 := u4x0 h.g6.c571 (neg2 b30) (neg2 b50) (neg2 b54)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  exact u6x6 (d16888 v h) (neg2 b82) b34 b157 b156 (neg2 b158) b154

theorem d18169 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b77 : ¬ v 77 := u9x0 (d18129 v h) (neg2 b41) (neg2 b25) (neg2 b75) (neg2 b6) (neg2 b74) b76 (neg2 b3) b18
  have b80 : v 80 := u8x0 (d18153 v h) b78 (neg2 b41) b77 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b5 : v 5 := u7x6 (d15602 v h) (neg2 b79) b198 b234 b162 b27 b19
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b14 : ¬ v 14 := u8x1 (d16758 v h) (neg2 b41) (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  exact u12x12 (d15045 v h) b78 (neg2 b74) b14 b44 b77 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b5) (neg2 b6) (neg2 b17)

theorem d18170 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 68 ∨ v 5 ∨ v 210 ∨ v 246 ∨ v 174 ∨ ¬ v 30 ∨ v 41 ∨ v 27 ∨ v 233 ∨ v 197 ∨ v 156 ∨ v 120 ∨ ¬ v 35 ∨ v 196 ∨ v 154 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b67 : ¬ v 67 := u4x1 (d7892 v h) b76 b11 b5
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b87 : v 87 := u16x4 (d18131 v h) b5 b68 (neg2 b30) (neg2 b77) b41 b27 b233 b197 b67 (neg2 b35) b196 (neg2 b101) b33 b76 b18
  have b43 : ¬ v 43 := u4x2 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b45)
  have b46 : v 46 := u5x2 h.g18.c2270 b43 b73 (neg2 b87) b76
  have b38 : ¬ v 38 := u4x1 h.g7.c639 (neg2 b37) (neg2 b45) (neg2 b46)
  have b42 : ¬ v 42 := u4x2 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b46)
  have b84 : ¬ v 84 := u6x4 (d11494 v h) b11 b210 b174 b246 b38
  have b88 : ¬ v 88 := u11x0 (d17835 v h) b42 b43 b196 b233 b197 b127 (neg2 b26) (neg2 b77) b27 b18
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d18171 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 75 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b72 : ¬ v 72 := u8x0 (d18136 v h) b176 b210 b246 b138 b12 (neg2 b69) b81
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b41 : ¬ v 41 := u8x0 (d18169 v h) (neg2 b25) (neg2 b75) (neg2 b6) (neg2 b74) b76 (neg2 b3) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b68 : ¬ v 68 := u5x0 (d18124 v h) b5 (neg2 b79) b27 b19
  have b80 : ¬ v 80 := u5x0 (d18143 v h) (neg2 b79) b5 b27 b19
  have b77 : ¬ v 77 := u20x0 (d18170 v h) b68 b5 b210 b246 b174 (neg2 b30) b41 b27 b233 b197 b156 b120 (neg2 b35) b196 b154 (neg2 b74) b33 b76 b18
  have b20 : v 20 := u5x0 h.g13.c1457 b77 b22 (neg2 b75) b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b39 : ¬ v 39 := u4x3 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35)
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  exact u4x4 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36) (neg2 b37)

theorem d18172 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 8 ∨ ¬ v 5 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 197 ∨ v 125 ∨ v 156 ∨ v 120 ∨ v 115 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 81 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b80 : ¬ v 80 := u7x2 (d15025 v h) (neg2 b79) (neg2 b77) b27 b19 (neg2 b25) (neg2 b17)
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b84 : ¬ v 84 := u6x0 (d11343 v h) b250 b214 b178 b13 b39
  have b47 : v 47 := u5x2 h.g43.c5820 b13 b39 b189 b225
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b43 : ¬ v 43 := u4x2 h.g3.c297 (neg2 b6) (neg2 b14) (neg2 b47)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16888 v h) (neg2 b82) b34 b156 (neg2 b158) b154
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  exact u6x6 (d17228 v h) (neg2 b77) b27 b196 (neg2 b199) b198 b197

theorem d18173 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 85 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 75 ∨ v 19 ∨ v 154 ∨ ¬ v 74 ∨ v 81 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b50 : v 50 := u3x2 h.g22.c3100 (neg2 b101) (neg2 b89)
  have b157 : v 157 := u6x2 (d16890 v h) (neg2 b74) b18 b156 (neg2 b158) b154
  have b26 : ¬ v 26 := u4x1 h.g6.c561 (neg2 b25) (neg2 b49) (neg2 b50)
  exact u3x3 h.g26.c3486 (neg2 b157) (neg2 b80) b26

theorem d18174 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b75 : v 75 := u9x0 (d18168 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b41 : ¬ v 41 := u8x0 (d18169 v h) (neg2 b25) (neg2 b75) (neg2 b6) (neg2 b74) b76 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b80 : ¬ v 80 := u10x0 (d18173 v h) b85 b27 (neg2 b25) (neg2 b75) b19 b154 (neg2 b74) b81 b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b115 : ¬ v 115 := u9x0 (d18142 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b5 : v 5 := u11x0 (d18171 v h) (neg2 b79) (neg2 b25) (neg2 b75) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 (neg2 b3) b18
  have b111 : v 111 := u5x4 (d17898 v h) b110 (neg2 b5) (neg2 b101) (neg2 b6)
  have b77 : v 77 := u6x1 (d12346 v h) b80 (neg2 b5) (neg2 b6) (neg2 b35) b78
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b8 : v 8 := u17x1 (d18172 v h) (neg2 b77) (neg2 b5) (neg2 b79) (neg2 b25) b197 b125 b156 b120 b115 (neg2 b35) (neg2 b6) (neg2 b74) b81 b189 (neg2 b3) b18
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d18175 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 21 ∨ ¬ v 8 ∨ v 79 ∨ v 80 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u4x3 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  exact u5x5 h.g20.c2709 b52 b53 b78 b79 b80

theorem d18176 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 26 ∨ v 36 ∨ ¬ v 7 ∨ v 79 ∨ v 80 ∨ v 78 ∨ ¬ v 35 ∨ v 73 ∨ ¬ v 2 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b42)
  have b43 : ¬ v 43 := u7x2 (d18134 v h) b80 b44 b36 b79 b78 (neg2 b35)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d18177 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 42 ∨ ¬ v 11 ∨ v 23 ∨ ¬ v 31 ∨ v 127 ∨ v 20 ∨ v 36 ∨ ¬ v 7 ∨ ¬ v 77 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 27 ∨ v 233 ∨ v 197 ∨ v 161 ∨ v 196 ∨ v 160 ∨ ¬ v 101 ∨ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b87 : v 87 := u14x6 (d18133 v h) b43 b20 b36 b127 (neg2 b7) (neg2 b77) b85 b27 b233 b197 b196 (neg2 b101) b18
  have b88 : ¬ v 88 := u11x0 (d17835 v h) b42 b43 b196 b233 b197 b127 (neg2 b26) (neg2 b77) b27 b18
  have b46 : v 46 := u5x2 h.g18.c2270 b43 b73 (neg2 b87) b76
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b163 : ¬ v 163 := u6x2 (d17172 v h) (neg2 b77) b27 b161 b162 b160
  have b199 : v 199 := u8x0 (d15897 v h) b44 (neg2 b7) (neg2 b2) b42 b127 b20 b18
  have b235 : v 235 := u7x2 (d15236 v h) b127 b23 b163 (neg2 b31) b18 (neg2 b26)
  exact u7x7 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199) (neg2 b235)

theorem d18178 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 8 ∨ v 79 ∨ v 80 ∨ v 78 ∨ ¬ v 35 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  exact u7x7 (d18134 v h) b80 b44 (neg2 b43) b36 b79 b78 (neg2 b35)

theorem d18179 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 43 ∨ v 20 ∨ v 36 ∨ v 5 ∨ v 79 ∨ v 80 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 27 ∨ ¬ v 25 ∨ v 233 ∨ v 197 ∨ v 161 ∨ ¬ v 35 ∨ v 196 ∨ v 160 ∨ ¬ v 101 ∨ v 76 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b11 : v 11 := u4x1 (d7895 v h) b76 b5 b13
  have b42 : ¬ v 42 := u13x0 (d18176 v h) (neg2 b11) (neg2 b31) (neg2 b26) b36 (neg2 b7) b79 b80 b78 (neg2 b35) b73 (neg2 b2) b76
  exact u23x23 (d18177 v h) b43 b42 (neg2 b11) b23 (neg2 b31) b127 b20 b36 (neg2 b7) (neg2 b77) b376 b348 b320 b85 b27 b233 b197 b161 b196 b160 (neg2 b101) b76 b18

theorem d18180 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b75 : v 75 := u9x0 (d18168 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b41 : ¬ v 41 := u8x0 (d18169 v h) (neg2 b25) (neg2 b75) (neg2 b6) (neg2 b74) b76 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b80 : ¬ v 80 := u10x0 (d18173 v h) b85 b27 (neg2 b25) (neg2 b75) b19 b154 (neg2 b74) b81 b18
  have b79 : ¬ v 79 := u10x0 (d18174 v h) (neg2 b25) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1219 (neg2 b69) b78 b79 b80
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b5 : ¬ v 5 := u5x1 (d17898 v h) b110 (neg2 b101) (neg2 b6) b111
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b43 : ¬ v 43 := u7x0 (d18178 v h) (neg2 b8) b79 b80 b78 (neg2 b35) (neg2 b6)
  have b31 : ¬ v 31 := u23x0 (d18179 v h) b43 b20 b36 b5 b79 b80 b376 b348 b320 b85 b27 (neg2 b25) b233 b197 b161 (neg2 b35) b196 b160 (neg2 b101) b76 (neg2 b17) b18
  have b30 : v 30 := u5x2 h.g15.c1704 b27 b73 b31 b76
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b68 : ¬ v 68 := u4x1 (d14308 v h) b22 b11 (neg2 b75)
  exact u20x20 (d18170 v h) (neg2 b77) b68 b5 b210 b246 b174 (neg2 b30) b41 b27 b233 b197 b156 b120 (neg2 b35) b196 b154 (neg2 b74) b33 b76 b18

theorem d18181 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 46 ∨ v 43 ∨ v 22 ∨ v 5 ∨ v 233 ∨ v 197 ∨ v 196 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d18182 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 5 ∨ v 161 ∨ v 156 ∨ v 160 ∨ v 154 ∨ ¬ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b163 : ¬ v 163 := u5x1 (d17168 v h) b5 b161 b162 b160
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d18183 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 27 ∨ ¬ v 79 ∨ v 25 ∨ ¬ v 75 ∨ v 115 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b5 : ¬ v 5 := u13x2 (d18162 v h) (neg2 b78) (neg2 b79) (neg2 b27) b25 b115 (neg2 b35) (neg2 b6) b154 (neg2 b74) b33 b189 b18
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b29 : v 29 := u8x0 (d17607 v h) (neg2 b35) b80 b68 b25 (neg2 b6) (neg2 b106) (neg2 b79)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b12 : v 12 := u5x2 h.g11.c1243 b8 (neg2 b69) b14 b80
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b88 : v 88 := u8x0 (d18182 v h) b5 b161 b156 b160 b154 (neg2 b74) b18
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  exact u8x8 (d18181 v h) (neg2 b88) b46 b43 b22 b5 b233 b197 b196

theorem d18184 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 79 ∨ v 25 ∨ ¬ v 75 ∨ v 115 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b78 : ¬ v 78 := u13x0 (d18183 v h) (neg2 b27) (neg2 b79) b25 (neg2 b75) b115 (neg2 b35) (neg2 b6) (neg2 b74) b33 b189 (neg2 b3) b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b29 : v 29 := u6x2 (d12995 v h) b25 b110 (neg2 b80) b112 b66
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  exact u8x8 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18

theorem d18185 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 153 ∨ ¬ v 30 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37) (neg2 b38)

theorem d18186 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : ¬ v 25 := u9x0 (d18180 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b75 : v 75 := u9x0 (d18168 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b115 : ¬ v 115 := u9x0 (d18142 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b27 : ¬ v 27 := u12x0 (d18184 v h) (neg2 b79) b25 (neg2 b75) b115 (neg2 b35) (neg2 b6) (neg2 b74) b33 b189 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b29 : v 29 := u6x2 (d12995 v h) b25 b110 (neg2 b80) b112 b66
  have b26 : ¬ v 26 := u6x0 (d18185 v h) (neg2 b29) b153 (neg2 b30) (neg2 b2) b189
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  exact u8x8 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18

theorem d18187 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b115 : ¬ v 115 := u9x0 (d18142 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b75 : v 75 := u9x0 (d18168 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b25 : ¬ v 25 := u9x0 (d18180 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u9x0 (d18186 v h) (neg2 b35) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b12 : v 12 := u5x2 h.g11.c1210 b8 b77 b79 b80
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b41 : ¬ v 41 := u7x0 (d15471 v h) (neg2 b12) b80 b79 b77 (neg2 b3) (neg2 b17)
  have b38 : ¬ v 38 := u4x3 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35)
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b11 : v 11 := u6x0 (d11494 v h) b210 b174 b246 (neg2 b84) b38
  have b5 : v 5 := u8x1 (d18182 v h) b88 b161 b156 b160 b154 (neg2 b74) b18
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d18188 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 79 ∨ v 41 ∨ v 57 ∨ v 27 ∨ v 35 ∨ v 196 ∨ v 160 ∨ v 19 ∨ ¬ v 106 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b43 : v 43 := u5x2 h.g36.c4682 b5 b35 b189 b225
  have b163 : ¬ v 163 := u5x2 h.g36.c4673 b5 b35 b189 b225
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b68 : ¬ v 68 := u5x0 (d18124 v h) b5 (neg2 b79) b27 b19
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b59 : v 59 := u5x0 (d14127 v h) b57 b35 b5 (neg2 b199)
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  exact u4x4 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b59) (neg2 b61)

theorem d18189 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 77 ∨ v 87 ∨ ¬ v 79 ∨ v 85 ∨ v 27 ∨ v 75 ∨ v 124 ∨ v 196 ∨ ¬ v 101 ∨ v 81 ∨ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b42 : ¬ v 42 := u4x2 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b46)
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b127 : v 127 := u11x6 (d17835 v h) (neg2 b88) b42 b43 b196 b233 b197 (neg2 b26) (neg2 b77) b27 b18
  exact u5x5 (d17113 v h) b81 (neg2 b127) b124 b125 b126

theorem d18190 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 43 ∨ v 68 ∨ ¬ v 115 ∨ v 49 ∨ v 41 ∨ ¬ v 38 ∨ v 75 ∨ v 73 ∨ v 33 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  have b51 : ¬ v 51 := u7x2 (d8734 v h) b68 b49 b67 b66 b41 (neg2 b43)
  have b54 : ¬ v 54 := u4x3 h.g7.c667 (neg2 b37) (neg2 b38) (neg2 b53)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d18191 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 20 ∨ v 40 ∨ v 44 ∨ ¬ v 7 ∨ v 32 ∨ v 48 ∨ v 42 ∨ v 309 ∨ v 310 ∨ v 19 ∨ ¬ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b199 : v 199 := u8x0 (d15897 v h) b44 (neg2 b7) (neg2 b2) b42 b127 b20 b18
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b235 : ¬ v 235 := u6x1 (d16975 v h) b19 b310 (neg2 b74) b311 b309
  have b240 : ¬ v 240 := u6x0 (d16974 v h) b20 b310 (neg2 b74) b311 b309
  have b204 : ¬ v 204 := u5x3 h.g39.c5037 b20 b127 b44 b235
  exact u5x5 h.g45.c6388 b32 b40 b48 b204 b240

theorem d18192 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 40 ∨ v 44 ∨ ¬ v 7 ∨ v 32 ∨ v 48 ∨ v 42 ∨ v 309 ∨ ¬ v 77 ∨ ¬ v 79 ∨ v 310 ∨ v 27 ∨ v 35 ∨ v 19 ∨ ¬ v 74 ∨ v 81 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b127 : v 127 := u13x0 (d18191 v h) b20 b40 b44 (neg2 b7) b32 b48 b42 b309 b310 b19 (neg2 b74) b18
  have b126 : v 126 := u5x4 (d17113 v h) b81 (neg2 b127) b124 b125
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  have b163 : ¬ v 163 := u6x2 (d17172 v h) (neg2 b77) b27 b161 b162 b160
  exact u7x7 (d15893 v h) b235 (neg2 b7) (neg2 b2) b163 b199 b20 b18

theorem d18193 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 148 ∨ v 32 ∨ v 16 ∨ ¬ v 77 ∨ v 219 ∨ v 183 ∨ v 255 ∨ ¬ v 69 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b256 : ¬ v 256 := u5x2 (d17318 v h) (neg2 b77) b32 b254 b255
  exact u8x8 (d17392 v h) (neg2 b69) b148 b256 b182 b218 b219 b183 b16

theorem d18194 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 20 ∨ ¬ v 15 ∨ ¬ v 43 ∨ v 309 ∨ ¬ v 77 ∨ ¬ v 36 ∨ ¬ v 5 ∨ ¬ v 79 ∨ v 310 ∨ v 27 ∨ v 35 ∨ v 19 ∨ ¬ v 74 ∨ v 81 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b48 : ¬ v 48 := u4x3 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b40 : ¬ v 40 := u4x3 h.g1.c106 (neg2 b7) (neg2 b15) (neg2 b36)
  exact u17x17 (d18192 v h) b20 b40 b44 (neg2 b7) b32 b48 b42 b309 (neg2 b77) (neg2 b79) b310 b27 b35 b19 (neg2 b74) b81 b18

theorem d18195 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 127 ∨ v 23 ∨ v 47 ∨ ¬ v 13 ∨ v 42 ∨ v 34 ∨ ¬ v 2 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u5x4 h.g35.c4521 b18 b34 b42 b199
  have b63 : v 63 := u5x4 h.g43.c5930 b23 b127 b47 b199
  exact u4x4 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58) (neg2 b63)

theorem d18196 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 44 ∨ v 23 ∨ v 47 ∨ ¬ v 13 ∨ v 132 ∨ v 20 ∨ v 32 ∨ v 48 ∨ v 42 ∨ v 309 ∨ v 34 ∨ v 310 ∨ v 19 ∨ ¬ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : ¬ v 127 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b199 : v 199 := u9x0 (d18195 v h) b127 b23 b47 (neg2 b13) b42 b34 (neg2 b2) b18
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b235 : ¬ v 235 := u6x1 (d16975 v h) b19 b310 (neg2 b74) b311 b309
  have b240 : ¬ v 240 := u6x0 (d16974 v h) b20 b310 (neg2 b74) b311 b309
  have b204 : ¬ v 204 := u5x3 h.g39.c5037 b20 b127 b44 b235
  exact u5x5 h.g44.c6334 b32 b132 b48 b204 b240

theorem d18197 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 34 ∨ ¬ v 77 ∨ ¬ v 79 ∨ v 27 ∨ v 35 ∨ v 196 ∨ v 160 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  have b163 : ¬ v 163 := u6x2 (d17172 v h) (neg2 b77) b27 b161 b162 b160
  exact u5x5 h.g35.c4501 b18 b34 b163 b199 b235

theorem d18198 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 132 ∨ ¬ v 24 ∨ ¬ v 15 ∨ ¬ v 43 ∨ v 309 ∨ v 34 ∨ ¬ v 77 ∨ ¬ v 36 ∨ v 80 ∨ ¬ v 5 ∨ ¬ v 79 ∨ v 310 ∨ v 27 ∨ v 35 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 81 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b84 : ¬ v 84 := u9x0 (d18197 v h) b34 (neg2 b77) (neg2 b79) b27 b35 b196 b160 b18
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b48 : ¬ v 48 := u4x3 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b7 : ¬ v 7 := u16x0 (d18194 v h) b20 (neg2 b15) (neg2 b43) b309 (neg2 b77) (neg2 b36) (neg2 b5) (neg2 b79) b310 b27 b35 b19 (neg2 b74) b81 b18
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b8 : v 8 := u5x0 h.g11.c1225 (neg2 b69) b78 b14 b80
  have b44 : v 44 := u16x1 (d18196 v h) b127 b23 b47 (neg2 b13) b132 b20 b32 b48 b42 b309 b34 b310 b19 (neg2 b74) b18
  exact u4x4 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43) (neg2 b44)

theorem d18199 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 115 ∨ v 80 ∨ ¬ v 5 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 75 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u5x4 (d17898 v h) b110 (neg2 b5) (neg2 b101) (neg2 b6)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b28 : ¬ v 28 := u4x0 h.g6.c524 (neg2 b30) (neg2 b36) (neg2 b38)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b49 : ¬ v 49 := u8x0 (d16756 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  have b41 : ¬ v 41 := u7x1 (d18121 v h) (neg2 b25) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b34 : ¬ v 34 := u4x2 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b38)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b68 : ¬ v 68 := u5x4 (d12533 v h) b11 b210 b174 b246
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b43 : v 43 := u13x0 (d18189 v h) (neg2 b77) b87 (neg2 b79) b85 b27 b75 b124 b196 (neg2 b101) b81 b76 b18
  have b66 : v 66 := u11x0 (d18190 v h) (neg2 b43) b68 (neg2 b115) b49 b41 (neg2 b38) b75 b73 b33 b76
  have b15 : v 15 := u5x1 (d16815 v h) b219 (neg2 b66) b183 b255
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b24 : v 24 := u10x0 (d18193 v h) b148 b32 b16 (neg2 b77) b219 b183 b255 (neg2 b69) (neg2 b74)
  have b84 : ¬ v 84 := u9x0 (d18197 v h) b34 (neg2 b77) (neg2 b79) b27 b35 b196 b160 b18
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  have b20 : v 20 := u20x0 (d18198 v h) b132 (neg2 b24) (neg2 b15) (neg2 b43) b309 b34 (neg2 b77) (neg2 b36) b80 (neg2 b5) (neg2 b79) b310 b27 b35 b19 (neg2 b6) (neg2 b74) b81 b18
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b7 : ¬ v 7 := u4x0 h.g0.c50 (neg2 b15) (neg2 b20) (neg2 b24)
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d18200 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ v 87 ∨ v 233 ∨ v 125 ∨ v 197 ∨ v 89 ∨ v 85 ∨ ¬ v 30 ∨ ¬ v 25 ∨ v 75 ∨ v 124 ∨ v 196 ∨ ¬ v 101 ∨ v 81 ∨ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b42 : ¬ v 42 := u4x2 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b46)
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  exact u8x8 (d15844 v h) b42 b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)

theorem d18201 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 43 ∨ v 77 ∨ v 80 ∨ ¬ v 5 ∨ v 78 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  exact u4x4 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43) (neg2 b47)

theorem d18202 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 77 ∨ v 80 ∨ ¬ v 5 ∨ v 78 ∨ ¬ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u7x0 (d18201 v h) (neg2 b43) b77 b80 (neg2 b5) b78 (neg2 b6)
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b47 : ¬ v 47 := u4x3 h.g3.c297 (neg2 b6) (neg2 b14) (neg2 b43)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d18203 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 80 ∨ ¬ v 5 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 75 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u5x4 (d17898 v h) b110 (neg2 b5) (neg2 b101) (neg2 b6)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b49 : ¬ v 49 := u8x0 (d16756 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b41 : ¬ v 41 := u7x1 (d18121 v h) (neg2 b25) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b77 : ¬ v 77 := u14x0 (d18199 v h) (neg2 b115) b80 (neg2 b5) (neg2 b79) (neg2 b25) b75 b35 (neg2 b6) (neg2 b74) b33 b76 (neg2 b3) b18
  have b43 : ¬ v 43 := u7x0 (d18202 v h) b77 b80 (neg2 b5) b78 (neg2 b6) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b14 : ¬ v 14 := u9x0 (d17666 v h) b77 b43 b35 (neg2 b5) b80 b78 b27 (neg2 b6)
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b44 : ¬ v 44 := u4x2 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b46)
  have b8 : v 8 := u5x0 h.g11.c1198 b77 b78 b14 b80
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  exact u5x5 h.g39.c5034 b20 b127 b44 b199 b235

theorem d18204 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 233 ∨ v 161 ∨ v 197 ∨ ¬ v 79 ∨ v 89 ∨ v 93 ∨ ¬ v 30 ∨ v 41 ∨ ¬ v 38 ∨ v 35 ∨ v 196 ∨ v 160 ∨ v 154 ∨ ¬ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b34 : v 34 := u5x1 h.g35.c4501 b18 b163 b199 b235
  have b122 : ¬ v 122 := u5x1 h.g35.c4474 b18 b163 b199 b235
  have b26 : ¬ v 26 := u4x0 h.g6.c515 (neg2 b30) (neg2 b34) (neg2 b38)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u6x6 (d16890 v h) (neg2 b74) b18 b157 b156 (neg2 b158) b154

theorem d18205 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 25 ∨ v 75 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b49 : ¬ v 49 := u8x0 (d16756 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b41 : ¬ v 41 := u7x1 (d18121 v h) (neg2 b25) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b35 : ¬ v 35 := u8x0 (d18187 v h) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b5 : v 5 := u11x0 (d18188 v h) (neg2 b79) b41 b57 b27 b35 b196 b160 b19 (neg2 b106) b189
  have b116 : ¬ v 116 := u16x0 (d18204 v h) b233 b161 b197 (neg2 b79) b89 b93 (neg2 b30) b41 (neg2 b38) b35 b196 b160 b154 (neg2 b74) b18
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b80 : v 80 := u13x1 (d18203 v h) (neg2 b115) (neg2 b5) (neg2 b79) (neg2 b25) b75 b35 (neg2 b6) (neg2 b74) b33 b76 (neg2 b3) b18
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d18206 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 75 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : ¬ v 79 := u10x0 (d18205 v h) (neg2 b25) b75 (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b5 : ¬ v 5 := u5x1 (d17898 v h) b110 (neg2 b101) (neg2 b6) b111
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  exact u7x7 (d15558 v h) b76 b75 (neg2 b26) (neg2 b77) (neg2 b2) b27 b5

theorem d18207 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 246 ∨ v 210 ∨ ¬ v 78 ∨ ¬ v 116 ∨ v 313 ∨ v 75 ∨ ¬ v 6 ∨ ¬ v 101 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inl z))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b49 : ¬ v 49 := u7x0 (d18166 v h) (neg2 b41) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b248 : ¬ v 248 := u5x2 (d17298 v h) b12 (neg2 b69) b246 b247
  have b212 : ¬ v 212 := u5x2 (d17251 v h) b12 (neg2 b69) b211 b210
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b315 : v 315 := u5x1 (d16978 v h) b248 (neg2 b78) b314 b313
  exact u2x2 h.g49.c6876 (neg2 b315) b212

theorem d18208 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 66 ∨ v 314 ∨ v 302 ∨ v 12 ∨ v 41 ∨ v 210 ∨ ¬ v 5 ∨ ¬ v 27 ∨ ¬ v 78 ∨ ¬ v 116 ∨ v 25 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b240 : v 240 := u4x0 (d8044 v h) b25 b49 b41
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b212 : ¬ v 212 := u5x2 (d17251 v h) b12 (neg2 b69) b211 b210
  have b303 : ¬ v 303 := u2x0 h.g48.c6777 b212
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b7 : v 7 := u5x1 (d16960 v h) (neg2 b240) (neg2 b66) b302 b303
  have b28 : v 28 := u6x1 (d16982 v h) (neg2 b240) b315 (neg2 b78) b314 b313
  exact u4x4 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27) (neg2 b28)

theorem d18209 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 314 ∨ v 302 ∨ v 41 ∨ v 246 ∨ v 210 ∨ ¬ v 5 ∨ ¬ v 27 ∨ ¬ v 78 ∨ ¬ v 116 ∨ v 25 ∨ v 75 ∨ ¬ v 6 ∨ v 73 ∨ ¬ v 69 ∨ v 76 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inl z))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b12 : ¬ v 12 := u8x0 (d17823 v h) b41 b75 b25 (neg2 b6) b76 b73 (neg2 b3)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b49 : v 49 := u13x0 (d18208 v h) (neg2 b66) b314 b302 b12 b41 b210 (neg2 b5) (neg2 b27) (neg2 b78) (neg2 b116) b25 (neg2 b69)
  have b57 : ¬ v 57 := u7x4 (d16681 v h) (neg2 b49) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b204 : v 204 := u4x0 (d8040 v h) b25 b41 b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b248 : ¬ v 248 := u5x2 (d17298 v h) b12 (neg2 b69) b246 b247
  have b315 : v 315 := u5x1 (d16978 v h) b248 (neg2 b78) b314 b313
  have b303 : v 303 := u4x3 (d16957 v h) b248 (neg2 b66) b302
  have b28 : v 28 := u3x2 h.g49.c6880 (neg2 b315) (neg2 b204)
  have b7 : v 7 := u3x2 h.g48.c6781 (neg2 b303) (neg2 b204)
  exact u4x4 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27) (neg2 b28)

theorem d18210 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 75 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b25 : ¬ v 25 := u9x0 (d18206 v h) b75 (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b35 : ¬ v 35 := u8x0 (d18187 v h) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b78 : v 78 := u7x1 (d18165 v h) b80 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b30 : ¬ v 30 := u4x1 h.g6.c527 (neg2 b29) (neg2 b37) (neg2 b38)
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b41 : ¬ v 41 := u12x0 (d18207 v h) b246 b210 (neg2 b78) (neg2 b116) b313 b75 (neg2 b6) (neg2 b101) b76 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b12 : ¬ v 12 := u8x0 (d17823 v h) b41 b75 b25 (neg2 b6) b76 b73 (neg2 b3)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b176 : ¬ v 176 := u5x2 (d17195 v h) b12 (neg2 b69) b175 b174
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b66 : ¬ v 66 := u17x0 (d18209 v h) b314 b302 b41 b246 b210 (neg2 b5) (neg2 b27) (neg2 b78) (neg2 b116) b25 b75 (neg2 b6) b73 (neg2 b69) b76 (neg2 b3)
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b43 : ¬ v 43 := u4x2 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  exact u5x5 h.g18.c2267 b43 b73 b46 b75 b76

theorem d18211 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 79 ∨ v 25 ∨ v 75 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b57 : ¬ v 57 := u7x4 (d16686 v h) (neg2 b41) b75 (neg2 b6) b76 b73 (neg2 b3)
  have b49 : ¬ v 49 := u7x0 (d18166 v h) (neg2 b41) b75 (neg2 b6) b73 b76 (neg2 b3)
  have b5 : v 5 := u5x0 h.g36.c4682 b35 b43 b189 b225
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b153 : ¬ v 153 := u4x3 (d8037 v h) b25 b57 b49
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b261 : v 261 := u3x0 (d12732 v h) b8 (neg2 b168)
  have b80 : v 80 := u5x4 h.g11.c1210 b8 b77 b12 b79
  have b16 : v 16 := u5x4 h.g11.c1239 b8 (neg2 b69) b12 b79
  have b72 : ¬ v 72 := u5x4 h.g11.c1238 b8 (neg2 b69) b12 b79
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b32 : ¬ v 32 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u12x1 (d17800 v h) (neg2 b21) (neg2 b29) (neg2 b80) b8 (neg2 b83) b165 b57 (neg2 b20) (neg2 b78) b25 (neg2 b69)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d18212 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b35 : ¬ v 35 := u8x0 (d18187 v h) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b25 : ¬ v 25 := u9x0 (d18206 v h) b75 (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u9x0 (d18210 v h) b75 (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b70 : ¬ v 70 := u5x1 (d14912 v h) (neg2 b110) (neg2 b74) (neg2 b3) (neg2 b17)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b41 : ¬ v 41 := u12x0 (d18211 v h) b79 b25 b75 b35 (neg2 b6) (neg2 b74) b118 b76 b189 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b12 : ¬ v 12 := u8x0 (d17823 v h) b41 b75 b25 (neg2 b6) b76 b73 (neg2 b3)
  have b80 : v 80 := u5x4 h.g11.c1210 b8 b77 b12 b79
  have b16 : v 16 := u5x4 h.g11.c1239 b8 (neg2 b69) b12 b79
  have b72 : ¬ v 72 := u5x4 h.g11.c1238 b8 (neg2 b69) b12 b79
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b32 : ¬ v 32 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b27)
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b43 : ¬ v 43 := u13x0 (d17824 v h) (neg2 b115) b12 (neg2 b5) b41 b25 (neg2 b27) b154 (neg2 b74) (neg2 b6) b118 b79 b18
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b48 : ¬ v 48 := u4x3 h.g7.c643 (neg2 b38) (neg2 b40) (neg2 b46)
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b66 : v 66 := u5x2 h.g17.c2142 b41 b45 b67 (neg2 b88)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b7 : v 7 := u3x2 h.g22.c3169 (neg2 b110) (neg2 b66)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b21 : v 21 := u5x1 h.g12.c1418 b18 (neg2 b74) b71 b72
  have b42 : v 42 := u5x0 h.g17.c2223 b45 b70 b71 (neg2 b88)
  have b57 : v 57 := u12x7 (d17800 v h) (neg2 b21) (neg2 b37) (neg2 b29) (neg2 b80) b8 (neg2 b83) b165 (neg2 b20) (neg2 b78) b25 (neg2 b69)
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g4.c343 (neg2 b3) (neg2 b16) (neg2 b57)
  have b204 : ¬ v 204 := u5x3 h.g39.c5012 b8 b36 b44 b60
  exact u5x5 h.g44.c6336 b32 b132 b48 b204 b64

theorem d18213 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 41 ∨ v 8 ∨ v 80 ∨ v 77 ∨ ¬ v 6 ∨ v 73 ∨ v 76 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b12 : ¬ v 12 := u8x0 (d17613 v h) b43 (neg2 b41) b59 (neg2 b57) b76 b73 (neg2 b3)
  have b14 : v 14 := u5x3 h.g11.c1216 b8 b77 b12 b80
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  exact u4x4 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57) (neg2 b62)

theorem d18214 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 230 ∨ v 44 ∨ ¬ v 37 ∨ v 8 ∨ v 26 ∨ v 4 ∨ ¬ v 20 ∨ ¬ v 78 ∨ ¬ v 75 ∨ ¬ v 74 ∨ v 118 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b122 : v 122 := u5x1 h.g38.c4953 b8 b44 b194 b230
  have b36 : v 36 := u5x1 h.g39.c5007 b8 b44 b194 b230
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b21 : ¬ v 21 := u4x1 h.g5.c411 (neg2 b20) (neg2 b36) (neg2 b37)
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  exact u5x5 h.g12.c1421 b18 b21 (neg2 b74) (neg2 b75) b72

theorem d18215 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 270 ∨ v 315 ∨ v 247 ∨ v 93 ∨ ¬ v 78 ∨ v 313 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b248 : ¬ v 248 := u4x1 (d17297 v h) b93 b246 b247
  have b314 : v 314 := u5x3 (d16978 v h) b248 b315 (neg2 b78) b313
  have b176 : v 176 := u2x1 h.g49.c6868 (neg2 b314)
  exact u3x3 h.g45.c6509 (neg2 b270) (neg2 b176) b30

theorem d18216 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 37 ∨ v 26 ∨ v 4 ∨ ¬ v 116 ∨ ¬ v 27 ∨ ¬ v 79 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b78 : v 78 := u7x1 (d18165 v h) b80 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b57 : ¬ v 57 := u9x0 (d18213 v h) (neg2 b41) b8 b80 b77 (neg2 b6) b73 b76 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : v 194 := u13x0 (d18214 v h) b230 b44 (neg2 b37) b8 b26 b4 (neg2 b20) (neg2 b78) (neg2 b75) (neg2 b74) b118 b18
  have b267 : ¬ v 267 := u3x0 h.g45.c6481 (neg2 b194) b18
  have b315 : ¬ v 315 := u3x0 h.g49.c6878 (neg2 b194) b26
  have b271 : ¬ v 271 := u3x0 h.g45.c6514 (neg2 b194) b26
  have b193 : v 193 := u6x5 (d16898 v h) (neg2 b74) b18 (neg2 b194) b190 b192
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : v 270 := u4x3 (d17376 v h) b25 b271 b272
  have b92 : v 92 := u2x1 h.g28.c3714 (neg2 b193)
  have b30 : v 30 := u8x0 (d18215 v h) (neg2 b270) b315 b247 b93 (neg2 b78) b313 (neg2 b79)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b14 : ¬ v 14 := u7x2 (d16793 v h) (neg2 b41) (neg2 b49) (neg2 b6) b76 b73 (neg2 b3)
  exact u5x5 h.g11.c1216 b8 b77 b12 b14 b80

theorem d18217 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 79 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b75 : v 75 := u8x0 (d18212 v h) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b35 : ¬ v 35 := u8x0 (d18187 v h) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b5 : v 5 := u7x6 (d12483 v h) (neg2 b84) b35 b197 b161 b160 b196
  have b78 : v 78 := u7x1 (d18165 v h) b80 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b41 : ¬ v 41 := u14x0 (d18216 v h) (neg2 b37) b26 b4 (neg2 b116) (neg2 b27) (neg2 b79) (neg2 b75) (neg2 b6) (neg2 b74) b118 b76 (neg2 b3) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  exact u4x4 (d17366 v h) b266 b267 (neg2 b122) b18

theorem d18218 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 22 ∨ v 41 ∨ ¬ v 25 ∨ v 27 ∨ ¬ v 79 ∨ v 197 ∨ v 161 ∨ v 35 ∨ v 196 ∨ v 160 ∨ v 19 ∨ ¬ v 106 ∨ v 73 ∨ v 33 ∨ v 76 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b163 : ¬ v 163 := u5x2 h.g36.c4673 b5 b35 b189 b225
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b68 : ¬ v 68 := u5x0 (d18124 v h) b5 (neg2 b79) b27 b19
  have b57 : v 57 := u11x3 (d18188 v h) b5 (neg2 b79) b41 b27 b35 b196 b160 b19 (neg2 b106) b189
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b38 : v 38 := u5x2 h.g16.c1945 b35 b73 (neg2 b83) b76
  have b37 : v 37 := u8x1 (d18137 v h) b5 (neg2 b79) b27 (neg2 b83) b19 (neg2 b106) b33
  have b54 : v 54 := u5x3 h.g42.c5593 b22 b127 b163 b62
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b49 : ¬ v 49 := u4x2 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g7.c667 (neg2 b37) (neg2 b38) (neg2 b54)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d18219 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 68 ∨ ¬ v 7 ∨ v 31 ∨ ¬ v 14 ∨ v 130 ∨ v 202 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 111 ∨ ¬ v 21 ∨ v 72 ∨ v 27 ∨ v 120 ∨ v 82 ∨ ¬ v 6 ∨ ¬ v 101 ∨ v 33 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b66 : v 66 := u5x2 h.g15.c1816 b33 b37 b67 b68
  have b153 : v 153 := u5x2 h.g39.c5152 b9 b37 b189 b225
  have b45 : v 45 := u5x2 h.g40.c5170 b9 b37 b189 b225
  have b70 : v 70 := u5x2 h.g16.c1900 b34 b37 (neg2 b83) b72
  have b152 : v 152 := u4x2 (d17162 v h) (neg2 b66) (neg2 b153) b151
  have b44 : ¬ v 44 := u4x2 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b45)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b84 : ¬ v 84 := u3x1 h.g25.c3454 (neg2 b152) b33
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b168 : v 168 := u7x3 (d14986 v h) b132 b31 (neg2 b14) b204 b27 (neg2 b6)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u3x3 (d12732 v h) b261 b8 (neg2 b168)

theorem d18220 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 79 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u9x0 (d18217 v h) (neg2 b79) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b75 : v 75 := u8x0 (d18212 v h) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b35 : ¬ v 35 := u8x0 (d18187 v h) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b41 : ¬ v 41 := u8x0 (d18169 v h) (neg2 b25) (neg2 b75) (neg2 b6) (neg2 b74) b76 (neg2 b3) b18
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b80 : ¬ v 80 := u10x0 (d18173 v h) b85 b27 (neg2 b25) (neg2 b75) b19 b154 (neg2 b74) b81 b18
  have b72 : ¬ v 72 := u8x0 (d18136 v h) b176 b210 b246 b138 b12 (neg2 b69) b81
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b5 : v 5 := u17x0 (d18218 v h) b22 b41 (neg2 b25) b27 (neg2 b79) b197 b161 b35 b196 b160 b19 (neg2 b106) b73 b33 b76 b189
  have b111 : v 111 := u5x4 (d17898 v h) b110 (neg2 b5) (neg2 b101) (neg2 b6)
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b68 : ¬ v 68 := u4x0 (d13174 v h) b23 b13 (neg2 b74)
  have b115 : ¬ v 115 := u19x0 (d18219 v h) b68 (neg2 b7) b31 (neg2 b14) b130 b202 b8 (neg2 b20) (neg2 b111) (neg2 b21) b72 b27 b120 b82 (neg2 b6) (neg2 b101) b33 b189
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  exact u4x4 (d17366 v h) b266 b267 (neg2 b122) b18

theorem d18221 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b35 : ¬ v 35 := u8x0 (d18187 v h) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b27 : ¬ v 27 := u9x0 (d18217 v h) (neg2 b79) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b25 : ¬ v 25 := u9x0 (d18220 v h) (neg2 b79) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  exact u3x3 h.g23.c3221 (neg2 b116) (neg2 b80) b25

theorem d18223 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 12 ∨ v 80 ∨ ¬ v 20 ∨ v 77 ∨ v 79 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  exact u5x5 h.g21.c2998 b60 b77 b62 b79 b80

theorem d18224 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 20 ∨ v 25 ∨ v 79 ∨ ¬ v 69 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b12 : v 12 := u5x2 h.g11.c1237 b8 (neg2 b69) b79 b80
  have b41 : ¬ v 41 := u7x0 (d15471 v h) (neg2 b12) b80 b79 b77 (neg2 b3) (neg2 b17)
  have b57 : ¬ v 57 := u8x0 (d18223 v h) (neg2 b12) b80 (neg2 b20) b77 b79 (neg2 b17) (neg2 b3)
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d18225 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 79 ∨ v 156 ∨ v 120 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b80 : v 80 := u7x0 (d18224 v h) (neg2 b20) b25 b79 (neg2 b69) (neg2 b17) (neg2 b3)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d18226 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b35 : ¬ v 35 := u8x0 (d18187 v h) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b75 : v 75 := u8x0 (d18212 v h) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b79 : ¬ v 79 := u8x0 (d18221 v h) (neg2 b6) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b27 : ¬ v 27 := u11x0 (d18225 v h) b79 b156 b120 b35 (neg2 b6) (neg2 b74) b33 b189 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b5 : ¬ v 5 := u5x1 (d17898 v h) b110 (neg2 b101) (neg2 b6) b111
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b25 : v 25 := u2x1 (d7927 v h) (neg2 b77)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b41 : ¬ v 41 := u9x1 (d18129 v h) (neg2 b77) (neg2 b25) (neg2 b75) (neg2 b6) (neg2 b74) b76 (neg2 b3) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b43 : v 43 := u5x2 h.g36.c4682 b5 b35 b189 b225
  have b163 : ¬ v 163 := u5x2 h.g36.c4673 b5 b35 b189 b225
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b88 : v 88 := u8x0 (d18182 v h) b5 b161 b156 b160 b154 (neg2 b74) b18
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b32 : ¬ v 32 := u7x0 (d15549 v h) (neg2 b75) (neg2 b26) (neg2 b74) (neg2 b2) (neg2 b25) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b45 : v 45 := u5x1 h.g18.c2385 b44 b78 b79 (neg2 b88)
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b80 : ¬ v 80 := u10x0 (d18173 v h) b85 b27 (neg2 b25) (neg2 b75) b19 b154 (neg2 b74) b81 b18
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b21 : v 21 := u5x1 h.g13.c1502 b20 (neg2 b74) (neg2 b75) b80
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b184 : ¬ v 184 := u5x2 h.g44.c6325 b32 b132 b204 b240
  have b168 : v 168 := u5x2 h.g38.c4829 b27 b35 (neg2 b199) b240
  have b48 : v 48 := u5x2 h.g44.c6334 b32 b132 b204 b240
  have b49 : ¬ v 49 := u8x0 (d18175 v h) (neg2 b21) (neg2 b8) b79 b80 b78 (neg2 b17) (neg2 b3)
  have b198 : v 198 := u5x3 (d17224 v h) b5 b196 (neg2 b199) b197
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  have b24 : ¬ v 24 := u4x1 h.g5.c445 (neg2 b21) (neg2 b45) (neg2 b48)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b256 : ¬ v 256 := u6x0 (d17023 v h) b24 b337 b338 b339 (neg2 b75)
  exact u4x4 (d17097 v h) b256 b380 (neg2 b92) b379

theorem d18227 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 75 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ v 73 ∨ v 76 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  exact u7x7 (d17677 v h) b75 b59 (neg2 b57) b76 b6 b73 (neg2 b3)

theorem d18233 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 37 ∨ ¬ v 45 ∨ ¬ v 46 ∨ ¬ v 35 ∨ v 75 ∨ v 73 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u4x2 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b61)
  have b62 : ¬ v 62 := u4x3 h.g8.c751 (neg2 b45) (neg2 b46) (neg2 b61)
  exact u5x5 h.g21.c2917 b59 b73 b62 b75 b76

theorem d18234 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 234 ∨ v 198 ∨ v 42 ∨ ¬ v 26 ∨ v 5 ∨ v 196 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b199 : ¬ v 199 := u5x4 (d13177 v h) b5 b196 (neg2 b67) b198
  exact u8x8 (d15844 v h) b42 b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)

theorem d18235 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 9 ∨ ¬ v 45 ∨ v 67 ∨ ¬ v 46 ∨ v 66 ∨ ¬ v 35 ∨ ¬ v 78 ∨ v 57 ∨ v 75 ∨ ¬ v 79 ∨ ¬ v 27 ∨ v 73 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b61 : ¬ v 61 := u8x0 (d18233 v h) (neg2 b37) (neg2 b45) (neg2 b46) (neg2 b35) b75 b73 b76
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b68 : ¬ v 68 := u7x1 (d15261 v h) (neg2 b78) b170 b242 b206 b29 b9
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d18236 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 254 ∨ v 182 ∨ ¬ v 77 ∨ ¬ v 78 ∨ ¬ v 79 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b146 : ¬ v 146 := u3x0 h.g25.c3412 (neg2 b78) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b184 : ¬ v 184 := u5x2 (d17214 v h) (neg2 b77) b32 b182 b183
  have b256 : ¬ v 256 := u5x2 (d17318 v h) (neg2 b77) b32 b254 b255
  have b220 : ¬ v 220 := u5x2 (d15377 v h) b32 b218 (neg2 b77) (neg2 b79)
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d18239 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 43 ∨ ¬ v 26 ∨ ¬ v 35 ∨ ¬ v 27 ∨ ¬ v 2 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b40 : ¬ v 40 := u4x3 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c550 (neg2 b27) (neg2 b32) (neg2 b43)
  exact u5x5 h.g44.c6145 b15 b40 b48 b189 b225

theorem d18240 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 77 ∨ ¬ v 78 ∨ ¬ v 79 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  exact u7x7 (d18236 v h) b32 b254 b182 (neg2 b77) (neg2 b78) (neg2 b79) b81

theorem d18242 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 42 ∨ v 86 ∨ v 43 ∨ ¬ v 26 ∨ v 66 ∨ v 5 ∨ ¬ v 35 ∨ ¬ v 78 ∨ v 57 ∨ v 75 ∨ ¬ v 79 ∨ v 196 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ v 73 ∨ ¬ v 69 ∨ v 33 ∨ v 76 ∨ v 189 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b67 : ¬ v 67 := u9x0 (d18234 v h) b234 b198 b42 (neg2 b26) b5 b196 (neg2 b25) b18
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b9 : ¬ v 9 := u4x0 h.g1.c135 (neg2 b11) (neg2 b45) (neg2 b46)
  have b37 : ¬ v 37 := u14x0 (d18235 v h) b9 (neg2 b45) b67 (neg2 b46) b66 (neg2 b35) (neg2 b78) b57 b75 (neg2 b79) (neg2 b27) b73 b76
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b153 : v 153 := u5x2 h.g39.c5152 b9 b37 b189 b225
  have b152 : ¬ v 152 := u2x1 (d16341 v h) (neg2 b68)
  have b151 : v 151 := u4x3 (d17160 v h) b86 (neg2 b153) b152
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b199 : v 199 := u8x2 (d15844 v h) b42 b234 (neg2 b26) b18 b127 b233 (neg2 b25)
  exact u6x6 (d17227 v h) b6 (neg2 b69) b196 (neg2 b199) b198 b197

theorem d18243 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 42 ∨ v 43 ∨ ¬ v 11 ∨ v 127 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 22 ∨ ¬ v 2 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b235 : ¬ v 235 := u7x6 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199)
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b54 : v 54 := u5x3 h.g42.c5591 b22 b127 b163 b235
  exact u4x4 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50) (neg2 b54)

theorem d18244 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ v 5 ∨ ¬ v 35 ∨ ¬ v 78 ∨ v 57 ∨ v 22 ∨ v 75 ∨ ¬ v 79 ∨ v 196 ∨ v 160 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b88 : ¬ v 88 := u22x0 (d18242 v h) b42 b86 b43 (neg2 b26) b66 b5 (neg2 b35) (neg2 b78) b57 b75 (neg2 b79) b196 (neg2 b25) (neg2 b27) b6 b73 (neg2 b69) b33 b76 b189 b18
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b163 : v 163 := u12x0 (d18243 v h) b42 b43 (neg2 b11) b127 b376 b348 b320 b85 b22 (neg2 b2) b18
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b161 : v 161 := u5x2 (d17168 v h) b5 (neg2 b163) b162 b160
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b37 : v 37 := u5x1 h.g16.c1898 b34 b70 b71 (neg2 b84)
  have b45 : v 45 := u5x1 h.g17.c2222 b42 b70 b71 b72
  have b9 : v 9 := u14x1 (d18235 v h) (neg2 b37) (neg2 b45) b67 (neg2 b46) b66 (neg2 b35) (neg2 b78) b57 b75 (neg2 b79) (neg2 b27) b73 b76
  exact u4x4 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45) (neg2 b46)

theorem d18245 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 11 ∨ ¬ v 78 ∨ v 93 ∨ v 85 ∨ ¬ v 12 ∨ ¬ v 79 ∨ ¬ v 69 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b146 : ¬ v 146 := u3x0 h.g25.c3412 (neg2 b78) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b16 : v 16 := u8x7 (d17392 v h) (neg2 b69) b148 b256 b182 b218 b219 b183
  have b15 : v 15 := u4x0 (d17265 v h) (neg2 b220) b218 b219
  exact u4x4 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12) (neg2 b16)

theorem d18246 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 5 ∨ ¬ v 35 ∨ ¬ v 78 ∨ v 57 ∨ v 22 ∨ v 75 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ v 154 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b26 : ¬ v 26 := u19x1 (d18244 v h) b43 b5 (neg2 b35) (neg2 b78) b57 b22 b75 (neg2 b79) b196 b160 (neg2 b25) (neg2 b27) b6 (neg2 b74) b33 b76 b189 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b163 : v 163 := u12x0 (d18243 v h) b42 b43 (neg2 b11) b127 b376 b348 b320 b85 b22 (neg2 b2) b18
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b71 : v 71 := u7x0 (d15923 v h) b72 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b161 : v 161 := u8x2 (d18182 v h) b88 b5 b156 b160 b154 (neg2 b74) b18
  exact u3x3 h.g26.c3509 (neg2 b161) (neg2 b71) b6

theorem d18247 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 88 ∨ v 192 ∨ v 120 ∨ v 228 ∨ v 48 ∨ v 26 ∨ v 16 ∨ v 190 ∨ ¬ v 78 ∨ v 226 ∨ ¬ v 74 ∨ v 118 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d18248 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 161 ∨ v 46 ∨ ¬ v 88 ∨ v 26 ∨ ¬ v 43 ∨ v 5 ∨ ¬ v 35 ∨ v 41 ∨ ¬ v 79 ∨ v 124 ∨ v 196 ∨ v 160 ∨ ¬ v 27 ∨ v 70 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b72 : v 72 := u5x4 h.g14.c1656 b26 b29 b70 (neg2 b79)
  have b67 : v 67 := u5x3 h.g17.c2160 b41 b45 b46 (neg2 b88)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b125 : ¬ v 125 := u3x0 h.g23.c3276 (neg2 b67) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b235 : v 235 := u12x1 (d11734 v h) (neg2 b69) b197 b161 b125 b198 b126 b162 b160 b124 b196 b6
  exact u5x5 (d17274 v h) b6 (neg2 b69) (neg2 b235) b233 b234

theorem d18249 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 34 ∨ v 146 ∨ v 182 ∨ v 254 ∨ v 218 ∨ v 16 ∨ v 40 ∨ v 93 ∨ v 70 ∨ ¬ v 69 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b83 : ¬ v 83 := u5x3 h.g16.c1902 b34 b37 b70 b40
  have b71 : v 71 := u5x3 h.g16.c1899 b34 b37 b70 b40
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b183 : ¬ v 183 := u3x0 h.g27.c3650 (neg2 b71) b16
  have b255 : ¬ v 255 := u3x0 h.g33.c4114 (neg2 b71) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3882 (neg2 b71) b16
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  exact u8x8 (d17392 v h) (neg2 b69) b148 b256 b182 b218 b219 b183 b16

theorem d18250 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 48 ∨ v 26 ∨ ¬ v 43 ∨ v 146 ∨ v 182 ∨ v 254 ∨ v 218 ∨ v 16 ∨ v 40 ∨ v 190 ∨ ¬ v 11 ∨ v 5 ∨ ¬ v 35 ∨ ¬ v 78 ∨ v 93 ∨ v 41 ∨ ¬ v 79 ∨ v 19 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 74 ∨ v 81 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b42 : v 42 := u14x0 (d18247 v h) (neg2 b88) b192 b120 b228 b48 b26 b16 b190 (neg2 b78) b226 (neg2 b74) b118 b18
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  have b34 : ¬ v 34 := u4x0 h.g7.c624 (neg2 b35) (neg2 b42) (neg2 b43)
  have b37 : v 37 := u12x0 (d18249 v h) b34 b146 b182 b254 b218 b16 b40 b93 b70 (neg2 b69) b81
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b161 : v 161 := u17x1 (d18248 v h) (neg2 b37) b46 (neg2 b88) b26 (neg2 b43) b5 (neg2 b35) b41 (neg2 b79) b124 b196 b160 (neg2 b27) b70 b6 (neg2 b69)
  have b87 : ¬ v 87 := u5x3 h.g17.c2145 b41 b45 b66 (neg2 b88)
  exact u2x2 h.g26.c3507 (neg2 b161) b87

theorem d18251 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 35 ∨ ¬ v 78 ∨ v 75 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b6 : ¬ v 6 := u7x0 (d18226 v h) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b32 : v 32 := u9x0 (d18245 v h) (neg2 b11) (neg2 b78) b93 b85 (neg2 b12) (neg2 b79) (neg2 b69) b81
  have b40 : ¬ v 40 := u4x3 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  have b43 : v 43 := u18x0 (d18246 v h) b5 (neg2 b35) (neg2 b78) b57 b22 b75 (neg2 b79) (neg2 b25) (neg2 b27) b6 b154 (neg2 b74) b33 b76 b189 (neg2 b17) b18
  have b26 : ¬ v 26 := u7x2 (d18239 v h) (neg2 b32) (neg2 b43) (neg2 b35) (neg2 b27) (neg2 b2) b189
  have b48 : ¬ v 48 := u4x3 h.g6.c550 (neg2 b27) (neg2 b32) (neg2 b43)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b88 : ¬ v 88 := u24x0 (d18250 v h) b48 b26 (neg2 b43) b146 b182 b254 b218 b16 b40 b190 (neg2 b11) b5 (neg2 b35) (neg2 b78) b93 b41 (neg2 b79) b19 (neg2 b27) b6 (neg2 b74) b81 b18
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b161 : v 161 := u8x2 (d18182 v h) b88 b5 b156 b160 b154 (neg2 b74) b18
  have b121 : v 121 := u8x2 (d17661 v h) b26 b157 b118 (neg2 b74) b154 (neg2 b79) b18
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  exact u7x7 (d15923 v h) b71 b72 b70 b26 b18 (neg2 b25) (neg2 b17)

theorem d18252 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 88 ∨ ¬ v 46 ∨ v 43 ∨ v 192 ∨ v 120 ∨ v 228 ∨ v 26 ∨ ¬ v 78 ∨ v 226 ∨ ¬ v 12 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d18253 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 309 ∨ ¬ v 88 ∨ v 43 ∨ v 120 ∨ v 228 ∨ v 26 ∨ v 34 ∨ ¬ v 78 ∨ v 226 ∨ v 19 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b194 : v 194 := u5x3 h.g36.c4709 b6 b122 b43 b230
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b311 : ¬ v 311 := u3x0 h.g49.c6845 (neg2 b194) b18
  have b235 : v 235 := u5x4 h.g35.c4504 b18 b34 b163 (neg2 b194)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  exact u6x6 (d16975 v h) b19 (neg2 b235) b310 (neg2 b74) b311 b309

theorem d18254 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 4 ∨ v 26 ∨ ¬ v 79 ∨ v 154 ∨ ¬ v 74 ∨ v 118 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  exact u8x8 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18

theorem d18255 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 43 ∨ ¬ v 5 ∨ ¬ v 35 ∨ ¬ v 78 ∨ v 226 ∨ v 174 ∨ v 246 ∨ v 210 ∨ v 75 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ v 154 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b11 : ¬ v 11 := u15x0 (d18252 v h) (neg2 b88) (neg2 b46) b43 b192 b120 b228 b26 (neg2 b78) b226 (neg2 b12) b6 (neg2 b74) b118 b18
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b68 : ¬ v 68 := u5x4 (d12533 v h) b11 b210 b174 b246
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b42 : v 42 := u15x0 (d18253 v h) b309 (neg2 b88) b43 b120 b228 b26 b34 (neg2 b78) b226 b19 b6 (neg2 b74) b118 b18
  have b4 : ¬ v 4 := u7x3 (d10785 v h) (neg2 b42) (neg2 b12) b75 b73 (neg2 b2) b76
  have b72 : ¬ v 72 := u8x0 (d18254 v h) b4 b26 (neg2 b79) b154 (neg2 b74) b118 b18
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b71 : v 71 := u7x0 (d15923 v h) b72 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b153 : v 153 := u6x4 (d17710 v h) (neg2 b29) (neg2 b35) (neg2 b5) (neg2 b27) b189
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b83 : ¬ v 83 := u5x3 h.g16.c1900 b34 b37 b70 b72
  have b127 : ¬ v 127 := u6x2 (d17115 v h) b6 (neg2 b69) b124 b125 b126
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b121 : v 121 := u15x0 (d17755 v h) b118 b196 b233 b197 b26 b120 b43 b127 b6 (neg2 b74) b154 (neg2 b69) (neg2 b79) b18
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b67 : v 67 := u5x3 h.g15.c1825 b33 b37 (neg2 b82) b68
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b151 : ¬ v 151 := u2x0 (d16340 v h) (neg2 b67)
  exact u4x4 (d17160 v h) b86 (neg2 b153) b152 b151

theorem d18256 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 35 ∨ ¬ v 78 ∨ v 75 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : v 5 := u13x0 (d18251 v h) (neg2 b35) (neg2 b78) b75 (neg2 b79) (neg2 b25) (neg2 b27) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b6 : ¬ v 6 := u7x0 (d18226 v h) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b88 : ¬ v 88 := u21x0 (d18255 v h) b43 (neg2 b5) (neg2 b35) (neg2 b78) b226 b174 b246 b210 b75 (neg2 b79) (neg2 b25) (neg2 b27) b6 b154 (neg2 b74) b33 b76 b189 (neg2 b17) b18
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b121 : v 121 := u8x2 (d17661 v h) b26 b157 b118 (neg2 b74) b154 (neg2 b79) b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b4 : v 4 := u14x0 (d17691 v h) b158 b193 (neg2 b35) b26 (neg2 b121) b230 b192 (neg2 b27) (neg2 b25) b70 (neg2 b79) (neg2 b3) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b42 : ¬ v 42 := u7x0 (d10785 v h) (neg2 b12) b75 (neg2 b4) b73 (neg2 b2) b76
  have b50 : ¬ v 50 := u8x0 (d10787 v h) b73 (neg2 b2) b75 (neg2 b5) (neg2 b12) (neg2 b4) b76
  have b161 : v 161 := u6x3 (d17171 v h) b6 (neg2 b69) (neg2 b163) b162 b160
  have b235 : v 235 := u5x4 h.g35.c4471 b18 b127 b42 b50
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b234 : v 234 := u5x4 (d17274 v h) b6 (neg2 b69) (neg2 b235) b233
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  exact u3x3 h.g31.c3981 (neg2 b234) (neg2 b72) b6

theorem d18258 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 35 ∨ ¬ v 27 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b40 : ¬ v 40 := u4x3 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c550 (neg2 b27) (neg2 b32) (neg2 b43)
  exact u5x5 h.g44.c6145 b15 b40 b48 b189 b225

theorem d18259 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 78 ∨ v 75 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : v 5 := u13x0 (d18251 v h) (neg2 b35) (neg2 b78) b75 (neg2 b79) (neg2 b25) (neg2 b27) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b43 : v 43 := u13x0 (d18256 v h) (neg2 b35) (neg2 b78) b75 (neg2 b79) (neg2 b25) (neg2 b27) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b32 : ¬ v 32 := u6x0 (d18258 v h) (neg2 b43) (neg2 b5) (neg2 b35) (neg2 b27) b189
  have b29 : v 29 := u5x1 h.g14.c1667 b26 (neg2 b78) (neg2 b79) b32
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  exact u5x5 h.g40.c5170 b9 b37 b45 b189 b225

theorem d18260 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 35 ∨ v 22 ∨ v 75 ∨ ¬ v 2 ∨ v 76 ∨ v 189 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b153 : v 153 := u5x2 h.g36.c4664 b5 b35 b189 b225
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b163 : ¬ v 163 := u5x2 h.g36.c4673 b5 b35 b189 b225
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b235 : ¬ v 235 := u11x0 (d8652 v h) (neg2 b2) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5
  have b54 : v 54 := u5x3 h.g42.c5591 b22 b127 b163 b235
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  exact u4x4 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50) (neg2 b54)

theorem d18261 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 235 ∨ v 199 ∨ v 309 ∨ ¬ v 88 ∨ v 43 ∨ v 192 ∨ v 120 ∨ v 228 ∨ v 26 ∨ ¬ v 38 ∨ ¬ v 78 ∨ v 226 ∨ ¬ v 12 ∨ v 19 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b34 : v 34 := u15x7 (d18253 v h) b42 b309 (neg2 b88) b43 b120 b228 b26 (neg2 b78) b226 b19 b6 (neg2 b74) b118 b18
  have b122 : ¬ v 122 := u5x1 h.g35.c4492 b18 b42 b199 b235
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b4 : ¬ v 4 := u4x0 h.g3.c263 (neg2 b12) (neg2 b34) (neg2 b38)
  have b194 : v 194 := u5x3 h.g36.c4709 b6 b122 b43 b230
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  exact u6x6 (d16898 v h) (neg2 b74) b18 (neg2 b194) b190 b192 b193

theorem d18262 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 43 ∨ v 26 ∨ v 35 ∨ ¬ v 78 ∨ v 226 ∨ v 41 ∨ v 75 ∨ ¬ v 79 ∨ v 19 ∨ ¬ v 25 ∨ v 6 ∨ v 154 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b11 : ¬ v 11 := u15x0 (d18252 v h) (neg2 b88) (neg2 b46) b43 b192 b120 b228 b26 (neg2 b78) b226 (neg2 b12) b6 (neg2 b74) b118 b18
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b42 : v 42 := u19x0 (d18261 v h) b235 b199 b309 (neg2 b88) b43 b192 b120 b228 b26 (neg2 b38) (neg2 b78) b226 (neg2 b12) b19 b6 (neg2 b74) b118 b18
  have b4 : ¬ v 4 := u7x3 (d10785 v h) (neg2 b42) (neg2 b12) b75 b73 (neg2 b2) b76
  have b34 : ¬ v 34 := u4x0 h.g7.c627 (neg2 b38) (neg2 b42) (neg2 b46)
  have b72 : ¬ v 72 := u8x0 (d18254 v h) b4 b26 (neg2 b79) b154 (neg2 b74) b118 b18
  have b163 : v 163 := u5x2 h.g35.c4501 b18 b34 b199 b235
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b37 : v 37 := u5x1 h.g16.c1900 b34 b70 (neg2 b83) b72
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d18263 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 26 ∨ v 35 ∨ ¬ v 78 ∨ v 226 ∨ v 41 ∨ v 75 ∨ ¬ v 79 ∨ v 19 ∨ ¬ v 25 ∨ v 6 ∨ v 154 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b88 : ¬ v 88 := u18x0 (d18262 v h) b43 b26 b35 (neg2 b78) b226 b41 b75 (neg2 b79) b19 (neg2 b25) b6 b154 (neg2 b74) b118 b76 (neg2 b17) b18
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b121 : v 121 := u8x2 (d17661 v h) b26 b157 b118 (neg2 b74) b154 (neg2 b79) b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b163 : v 163 := u5x2 h.g35.c4474 b18 (neg2 b122) b199 b235
  have b42 : v 42 := u5x2 h.g35.c4492 b18 (neg2 b122) b199 b235
  have b161 : v 161 := u6x3 (d17171 v h) b6 (neg2 b69) (neg2 b163) b162 b160
  have b4 : ¬ v 4 := u7x3 (d10785 v h) (neg2 b42) (neg2 b12) b75 b73 (neg2 b2) b76
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b72 : ¬ v 72 := u8x0 (d18254 v h) b4 b26 (neg2 b79) b154 (neg2 b74) b118 b18
  exact u7x7 (d15923 v h) b71 b72 b70 b26 b18 (neg2 b25) (neg2 b17)

theorem d18264 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 230 ∨ v 122 ∨ v 193 ∨ ¬ v 43 ∨ v 26 ∨ ¬ v 78 ∨ v 22 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 70 ∨ ¬ v 74 ∨ v 118 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b72 : ¬ v 72 := u8x0 (d18254 v h) b4 b26 (neg2 b79) b154 (neg2 b74) b118 b18
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b10 : ¬ v 10 := u9x0 (d15929 v h) b22 b70 b72 b26 b18 (neg2 b3) (neg2 b25) (neg2 b17)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  exact u4x4 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d18265 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 38 ∨ ¬ v 78 ∨ v 75 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b4 : v 4 := u16x0 (d18264 v h) b230 b122 b193 (neg2 b43) b26 (neg2 b78) b22 (neg2 b79) (neg2 b25) (neg2 b27) b70 (neg2 b74) b118 (neg2 b3) b18
  have b50 : ¬ v 50 := u8x0 (d10787 v h) b73 (neg2 b2) b75 (neg2 b5) (neg2 b12) (neg2 b4) b76
  have b34 : ¬ v 34 := u4x2 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b38)
  have b58 : v 58 := u5x4 h.g35.c4509 b18 b34 b163 b50
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  exact u5x5 h.g21.c2917 b59 b73 b62 b75 b76

theorem d18266 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 75 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b6 : ¬ v 6 := u7x0 (d18226 v h) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b35 : ¬ v 35 := u12x0 (d18259 v h) (neg2 b78) b75 (neg2 b79) (neg2 b25) (neg2 b27) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b5 : v 5 := u8x0 (d18260 v h) b35 b22 b75 (neg2 b2) b76 b189 b18
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b43 : v 43 := u17x0 (d18263 v h) b26 b35 (neg2 b78) b226 b41 b75 (neg2 b79) b19 (neg2 b25) b6 b154 (neg2 b74) b118 b76 (neg2 b17) b18
  have b88 : ¬ v 88 := u15x0 (d18265 v h) (neg2 b43) (neg2 b5) (neg2 b38) (neg2 b78) b75 (neg2 b79) (neg2 b25) (neg2 b27) b6 (neg2 b74) b118 b76 (neg2 b3) b18
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b121 : v 121 := u8x2 (d17661 v h) b26 b157 b118 (neg2 b74) b154 (neg2 b79) b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : v 161 := u6x3 (d17171 v h) b6 (neg2 b69) (neg2 b163) b162 b160
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b4 : v 4 := u3x2 h.g23.c3252 (neg2 b121) (neg2 b72)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b50 : ¬ v 50 := u8x0 (d10787 v h) b73 (neg2 b2) b75 (neg2 b5) (neg2 b12) (neg2 b4) b76
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b92 : ¬ v 92 := u3x1 h.g23.c3256 (neg2 b121) b50
  have b211 : v 211 := u6x1 (d7684 v h) (neg2 b79) b247 b175 b30 b11
  exact u2x2 h.g30.c3830 (neg2 b211) b92

theorem d18267 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 34 ∨ ¬ v 26 ∨ v 158 ∨ ¬ v 122 ∨ ¬ v 163 ∨ v 43 ∨ ¬ v 35 ∨ v 5 ∨ v 57 ∨ v 41 ∨ ¬ v 12 ∨ v 75 ∨ v 196 ∨ v 160 ∨ ¬ v 25 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b67 : ¬ v 67 := u9x0 (d18234 v h) b234 b198 b42 (neg2 b26) b5 b196 (neg2 b25) b18
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b10 : ¬ v 10 := u4x0 h.g3.c303 (neg2 b12) (neg2 b45) (neg2 b46)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b61 : ¬ v 61 := u8x0 (d18233 v h) (neg2 b37) (neg2 b45) (neg2 b46) (neg2 b35) b75 b73 b76
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d18268 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 163 ∨ v 43 ∨ ¬ v 35 ∨ v 5 ∨ v 57 ∨ v 75 ∨ v 196 ∨ v 160 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b88 : ¬ v 88 := u20x0 (d18267 v h) b34 (neg2 b26) b158 (neg2 b122) (neg2 b163) b43 (neg2 b35) b5 b57 b41 (neg2 b12) b75 b196 b160 (neg2 b25) (neg2 b74) b118 b76 b18
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b161 : v 161 := u5x2 (d17168 v h) b5 (neg2 b163) b162 b160
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b45 : v 45 := u5x1 h.g17.c2222 b42 b70 b71 b72
  have b61 : ¬ v 61 := u8x0 (d18233 v h) (neg2 b37) (neg2 b45) (neg2 b46) (neg2 b35) b75 b73 b76
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b199 : v 199 := u8x2 (d15844 v h) b42 b234 (neg2 b26) b18 b127 b233 (neg2 b25)
  exact u6x6 (d17227 v h) b6 (neg2 b69) b196 (neg2 b199) b198 b197

theorem d18269 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 35 ∨ v 5 ∨ v 57 ∨ v 22 ∨ v 75 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ v 154 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b163 : v 163 := u12x0 (d18243 v h) b42 b43 (neg2 b11) b127 b376 b348 b320 b85 b22 (neg2 b2) b18
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b26 : ¬ v 26 := u16x0 (d18268 v h) (neg2 b163) b43 (neg2 b35) b5 b57 b75 b196 b160 (neg2 b25) (neg2 b27) b6 (neg2 b74) b33 b76 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b72 : ¬ v 72 := u8x0 (d18254 v h) b4 b26 (neg2 b79) b154 (neg2 b74) b118 b18
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b71 : v 71 := u7x0 (d15923 v h) b72 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  exact u8x8 (d18182 v h) b88 b5 b161 b156 b160 b154 (neg2 b74) b18

theorem d18272 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 26 ∨ ¬ v 11 ∨ v 75 ∨ ¬ v 27 ∨ v 73 ∨ ¬ v 2 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d18273 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 43 ∨ ¬ v 11 ∨ v 127 ∨ v 75 ∨ ¬ v 27 ∨ ¬ v 101 ∨ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b50 : ¬ v 50 := u8x0 (d18272 v h) (neg2 b26) (neg2 b11) b75 (neg2 b27) b73 (neg2 b2) b76
  have b58 : v 58 := u5x4 h.g35.c4473 b18 b127 b42 b50
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b62 : ¬ v 62 := u4x3 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b58)
  exact u5x5 h.g21.c2917 b59 b73 b62 b75 b76

theorem d18274 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 110 ∨ v 57 ∨ v 30 ∨ v 22 ∨ v 75 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ v 154 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b35 : v 35 := u8x1 (d18260 v h) b5 b22 b75 (neg2 b2) b76 b189 b18
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b43 : v 43 := u16x0 (d18269 v h) (neg2 b35) b5 b57 b22 b75 (neg2 b79) (neg2 b25) (neg2 b27) b6 b154 (neg2 b74) b33 b76 (neg2 b17) b18
  have b26 : ¬ v 26 := u9x0 (d18273 v h) (neg2 b43) (neg2 b11) b127 b75 (neg2 b27) (neg2 b101) b76 b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b72 : ¬ v 72 := u8x0 (d18254 v h) b4 b26 (neg2 b79) b154 (neg2 b74) b118 b18
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b29 : v 29 := u5x1 h.g14.c1674 b26 b30 (neg2 b79) b72
  have b71 : v 71 := u7x0 (d15923 v h) b72 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b8 : v 8 := u3x2 h.g22.c3178 (neg2 b111) (neg2 b71)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b7 : ¬ v 7 := u4x0 h.g0.c20 (neg2 b11) (neg2 b8) (neg2 b12)
  have b88 : v 88 := u8x0 (d18182 v h) b5 b161 b156 b160 b154 (neg2 b74) b18
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  exact u5x5 h.g17.c2142 b41 b45 b66 b67 (neg2 b88)

theorem d18275 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 88 ∨ ¬ v 46 ∨ v 43 ∨ v 192 ∨ v 120 ∨ v 228 ∨ v 226 ∨ ¬ v 12 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d18276 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 309 ∨ ¬ v 88 ∨ v 43 ∨ v 34 ∨ v 120 ∨ v 228 ∨ v 226 ∨ v 19 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b194 : v 194 := u5x3 h.g36.c4709 b6 b122 b43 b230
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b311 : ¬ v 311 := u3x0 h.g49.c6845 (neg2 b194) b18
  have b235 : v 235 := u5x4 h.g35.c4504 b18 b34 b163 (neg2 b194)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  exact u6x6 (d16975 v h) b19 (neg2 b235) b310 (neg2 b74) b311 b309

theorem d18277 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 43 ∨ v 34 ∨ v 26 ∨ v 78 ∨ v 226 ∨ v 75 ∨ v 80 ∨ ¬ v 79 ∨ v 19 ∨ ¬ v 25 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b11 : ¬ v 11 := u13x0 (d18275 v h) (neg2 b88) (neg2 b46) b43 b192 b120 b228 b226 (neg2 b12) b6 (neg2 b74) b118 b18
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b42 : v 42 := u13x0 (d18276 v h) b309 (neg2 b88) b43 b34 b120 b228 b226 b19 b6 (neg2 b74) b118 b18
  have b4 : ¬ v 4 := u7x3 (d10785 v h) (neg2 b42) (neg2 b12) b75 b73 (neg2 b2) b76
  have b72 : ¬ v 72 := u8x0 (d18254 v h) b4 b26 (neg2 b79) b154 (neg2 b74) b118 b18
  have b10 : ¬ v 10 := u9x0 (d15929 v h) b22 b70 b72 b26 b18 (neg2 b3) (neg2 b25) (neg2 b17)
  have b71 : v 71 := u7x0 (d15923 v h) b72 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b8 : v 8 := u5x0 h.g12.c1249 b10 b78 (neg2 b71) b80
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x2 h.g3.c300 (neg2 b8) (neg2 b12) (neg2 b46)
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b127 : ¬ v 127 := u6x2 (d17115 v h) b6 (neg2 b69) b124 b125 b126
  exact u5x5 h.g39.c5034 b20 b127 b44 b199 b235

theorem d18278 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 78 ∨ v 75 ∨ v 80 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b88 : ¬ v 88 := u17x0 (d18277 v h) b43 b34 b26 b78 b226 b75 b80 (neg2 b79) b19 (neg2 b25) b6 (neg2 b74) b118 b76 (neg2 b3) b18
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b121 : v 121 := u8x2 (d17661 v h) b26 b157 b118 (neg2 b74) b154 (neg2 b79) b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b8 : ¬ v 8 := u4x0 h.g3.c300 (neg2 b12) (neg2 b44) (neg2 b46)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b71 : ¬ v 71 := u5x3 h.g11.c1222 b8 (neg2 b69) b78 b80
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b4 : v 4 := u14x0 (d17691 v h) b158 b193 (neg2 b35) b26 (neg2 b121) b230 b192 (neg2 b27) (neg2 b25) b70 (neg2 b79) (neg2 b3) b18
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b42 : ¬ v 42 := u7x0 (d10785 v h) (neg2 b12) b75 (neg2 b4) b73 (neg2 b2) b76
  have b50 : ¬ v 50 := u8x0 (d10787 v h) b73 (neg2 b2) b75 (neg2 b5) (neg2 b12) (neg2 b4) b76
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  exact u5x5 h.g35.c4471 b18 b127 b42 b50 b235

theorem d18279 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 5 ∨ v 78 ∨ v 75 ∨ v 80 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b43 : v 43 := u15x0 (d18278 v h) (neg2 b35) (neg2 b5) b78 b75 b80 (neg2 b79) (neg2 b25) (neg2 b27) b6 (neg2 b74) b118 b76 (neg2 b3) b18
  have b32 : ¬ v 32 := u6x0 (d18258 v h) (neg2 b43) (neg2 b5) (neg2 b35) (neg2 b27) b189
  have b29 : v 29 := u5x1 h.g14.c1658 b26 b70 (neg2 b79) b32
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  exact u5x5 h.g40.c5170 b9 b37 b45 b189 b225

theorem d18280 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 43 ∨ ¬ v 38 ∨ v 26 ∨ v 78 ∨ v 226 ∨ v 75 ∨ v 80 ∨ ¬ v 79 ∨ v 19 ∨ ¬ v 25 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b34 : v 34 := u17x2 (d18277 v h) (neg2 b88) b43 b26 b78 b226 b75 b80 (neg2 b79) b19 (neg2 b25) b6 (neg2 b74) b118 b76 (neg2 b3) b18
  have b4 : ¬ v 4 := u4x0 h.g3.c263 (neg2 b12) (neg2 b34) (neg2 b38)
  have b42 : ¬ v 42 := u4x2 h.g7.c627 (neg2 b34) (neg2 b38) (neg2 b46)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d18281 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 38 ∨ v 26 ∨ v 78 ∨ v 226 ∨ v 85 ∨ v 75 ∨ v 80 ∨ ¬ v 79 ∨ v 19 ∨ ¬ v 25 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b88 : ¬ v 88 := u17x0 (d18280 v h) b43 (neg2 b38) b26 b78 b226 b75 b80 (neg2 b79) b19 (neg2 b25) b6 (neg2 b74) b118 b76 (neg2 b3) b18
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b8 : ¬ v 8 := u4x0 h.g3.c300 (neg2 b12) (neg2 b44) (neg2 b46)
  have b36 : ¬ v 36 := u4x0 h.g7.c636 (neg2 b38) (neg2 b44) (neg2 b46)
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  exact u4x4 h.g3.c278 (neg2 b12) (neg2 b14) (neg2 b38) (neg2 b39)

theorem d18282 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 42 ∨ ¬ v 38 ∨ v 35 ∨ v 26 ∨ v 78 ∨ v 41 ∨ ¬ v 12 ∨ v 80 ∨ ¬ v 79 ∨ v 196 ∨ ¬ v 25 ∨ v 6 ∨ v 154 ∨ ¬ v 74 ∨ v 118 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b157 : v 157 := u8x1 (d17661 v h) b26 b121 b118 (neg2 b74) b154 (neg2 b79) b18
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b36 : v 36 := u5x0 h.g16.c2008 b77 b78 (neg2 b83) b80
  have b8 : ¬ v 8 := u4x0 h.g3.c272 (neg2 b12) (neg2 b36) (neg2 b38)
  have b71 : ¬ v 71 := u5x3 h.g11.c1222 b8 (neg2 b69) b78 b80
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b34 : ¬ v 34 := u4x2 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b38)
  exact u5x5 h.g35.c4519 b18 b34 b42 b199 b235

theorem d18283 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 80 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b6 : ¬ v 6 := u7x0 (d18226 v h) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b78 : ¬ v 78 := u11x0 (d18266 v h) b75 (neg2 b79) (neg2 b25) (neg2 b27) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b5 : v 5 := u17x0 (d18274 v h) b110 b57 b30 b22 b75 (neg2 b79) (neg2 b25) (neg2 b27) b6 b154 (neg2 b74) b33 b76 b189 (neg2 b17) b18
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b35 : ¬ v 35 := u15x0 (d18279 v h) (neg2 b5) b78 b75 b80 (neg2 b79) (neg2 b25) (neg2 b27) b6 (neg2 b74) b118 b76 b189 (neg2 b3) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b43 : v 43 := u17x0 (d18281 v h) (neg2 b38) b26 b78 b226 b85 b75 b80 (neg2 b79) b19 (neg2 b25) b6 (neg2 b74) b118 b76 (neg2 b3) b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b88 : ¬ v 88 := u18x0 (d18282 v h) b42 (neg2 b38) b35 b26 b78 b41 (neg2 b12) b80 (neg2 b79) b196 (neg2 b25) b6 b154 (neg2 b74) b118 (neg2 b17) b18
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b121 : v 121 := u8x2 (d17661 v h) b26 b157 b118 (neg2 b74) b154 (neg2 b79) b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b4 : v 4 := u3x2 h.g23.c3252 (neg2 b121) (neg2 b72)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b50 : ¬ v 50 := u8x0 (d10787 v h) b73 (neg2 b2) b75 (neg2 b5) (neg2 b12) (neg2 b4) b76
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b92 : ¬ v 92 := u3x1 h.g23.c3256 (neg2 b121) b50
  have b211 : v 211 := u6x1 (d7684 v h) (neg2 b79) b247 b175 b30 b11
  exact u2x2 h.g30.c3830 (neg2 b211) b92

theorem d18285 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 194 ∨ v 230 ∨ ¬ v 84 ∨ ¬ v 21 ∨ v 158 ∨ ¬ v 42 ∨ v 235 ∨ v 199 ∨ v 178 ∨ v 43 ∨ ¬ v 88 ∨ v 5 ∨ v 233 ∨ v 197 ∨ v 196 ∨ v 6 ∨ v 73 ∨ ¬ v 2 ∨ ¬ v 74 ∨ v 76 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b46 : v 46 := u8x1 (d18181 v h) (neg2 b88) b43 b22 b5 b233 b197 b196
  have b39 : ¬ v 39 := u4x1 h.g7.c642 (neg2 b38) (neg2 b46) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c124 (neg2 b2) (neg2 b42) (neg2 b47)
  exact u6x6 (d11343 v h) (neg2 b84) b250 b214 b178 b13 b39

theorem d18286 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ v 5 ∨ ¬ v 75 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b88 : v 88 := u8x0 (d18182 v h) b5 b161 b156 b160 b154 (neg2 b74) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b42 : v 42 := u8x0 (d15844 v h) b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)
  have b162 : v 162 := u11x5 (d15700 v h) (neg2 b75) b124 b196 b160 b126 b234 b198 (neg2 b69) b19 b6
  have b158 : ¬ v 158 := u5x2 h.g35.c4456 b18 b127 b199 b235
  have b41 : ¬ v 41 := u4x2 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b42)
  have b30 : ¬ v 30 := u8x0 (d15812 v h) (neg2 b42) b235 b199 (neg2 b26) b127 (neg2 b25) (neg2 b17)
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b12 : v 12 := u23x0 (d18285 v h) b194 b230 (neg2 b84) (neg2 b21) b158 (neg2 b42) b235 b199 b178 b43 (neg2 b88) b5 b233 b197 b196 b6 b73 (neg2 b2) (neg2 b74) b76 (neg2 b17) (neg2 b3)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : v 46 := u8x1 (d18181 v h) (neg2 b88) b43 b22 b5 b233 b197 b196
  have b11 : ¬ v 11 := u13x0 (d18275 v h) (neg2 b88) (neg2 b46) b43 b192 b120 b228 b226 (neg2 b12) b6 (neg2 b74) b118 b18
  have b67 : ¬ v 67 := u4x1 (d7892 v h) b76 b11 b5
  have b38 : v 38 := u6x5 (d11494 v h) b11 b210 b174 b246 (neg2 b84)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d18287 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 5 ∨ ¬ v 75 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b88 : v 88 := u8x0 (d18182 v h) b5 b161 b156 b160 b154 (neg2 b74) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b32 : ¬ v 32 := u7x0 (d15549 v h) (neg2 b75) (neg2 b26) (neg2 b74) (neg2 b2) (neg2 b25) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b43 : v 43 := u14x0 (d18286 v h) (neg2 b26) b5 (neg2 b75) (neg2 b79) (neg2 b25) (neg2 b27) b6 (neg2 b74) b118 b76 b189 (neg2 b3) b18
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u5x2 h.g36.c4700 b6 b122 b194 b230
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b157 : v 157 := u6x2 (d16890 v h) (neg2 b74) b18 b156 (neg2 b158) b154
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b198 : v 198 := u6x4 (d17227 v h) b6 (neg2 b69) b196 (neg2 b199) b197
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b220 : ¬ v 220 := u4x1 (d17264 v h) b89 b218 b219
  have b377 : ¬ v 377 := u2x0 h.g55.c7390 b220
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b24 : v 24 := u5x0 h.g44.c6242 b127 b163 b56 (neg2 b256)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g5.c445 (neg2 b21) (neg2 b24) (neg2 b45)
  exact u5x5 h.g44.c6178 b16 b122 b48 b56 b230

theorem d18288 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 26 ∨ ¬ v 75 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 70 ∨ ¬ v 74 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  exact u4x4 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25) (neg2 b29)

theorem d18289 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 75 ∨ v 124 ∨ v 196 ∨ v 160 ∨ v 19 ∨ v 6 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  exact u11x11 (d15700 v h) (neg2 b75) b124 b196 b160 b126 b162 b234 b198 (neg2 b69) b19 b6

theorem d18290 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 74 ∨ v 118 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b72 : ¬ v 72 := u8x0 (d18289 v h) (neg2 b75) b124 b196 b160 b19 b6 (neg2 b69)
  have b26 : v 26 := u9x1 (d18288 v h) b72 (neg2 b75) (neg2 b79) (neg2 b25) b70 (neg2 b74) (neg2 b17) b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  exact u13x13 (d18287 v h) (neg2 b26) b5 (neg2 b75) (neg2 b79) (neg2 b25) (neg2 b27) b6 (neg2 b74) b118 b76 b189 (neg2 b3) b18

theorem d18291 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u7x0 (d18226 v h) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b75 : ¬ v 75 := u11x0 (d18290 v h) (neg2 b79) (neg2 b25) (neg2 b27) b6 (neg2 b74) b118 b76 b189 (neg2 b3) b18
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b78 : ¬ v 78 := u11x0 (d18266 v h) b75 (neg2 b79) (neg2 b25) (neg2 b27) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b80 : v 80 := u11x1 (d18283 v h) b75 (neg2 b79) (neg2 b25) (neg2 b27) (neg2 b74) b33 b76 b189 (neg2 b3) b18
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b5 : v 5 := u17x0 (d18274 v h) b110 b57 b30 b22 b75 (neg2 b79) (neg2 b25) (neg2 b27) b6 b154 (neg2 b74) b33 b76 b189 (neg2 b17) b18
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  exact u8x8 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18

theorem d18292 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 22 ∨ v 57 ∨ v 75 ∨ v 196 ∨ v 160 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 74 ∨ v 33 ∨ v 76 ∨ v 189 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b41 : ¬ v 41 := u8x0 (d17682 v h) b75 (neg2 b27) (neg2 b25) b76 b6 (neg2 b69) b73
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b35 : v 35 := u8x1 (d18260 v h) b5 b22 b75 (neg2 b2) b76 b189 b18
  have b43 : ¬ v 43 := u9x1 (d18273 v h) (neg2 b26) (neg2 b11) b127 b75 (neg2 b27) (neg2 b101) b76 b18
  have b163 : ¬ v 163 := u16x1 (d18268 v h) (neg2 b26) b43 (neg2 b35) b5 b57 b75 b196 b160 (neg2 b25) (neg2 b27) b6 (neg2 b74) b33 b76 b18
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b42 : v 42 := u12x1 (d18243 v h) b163 b43 (neg2 b11) b127 b376 b348 b320 b85 b22 (neg2 b2) b18
  exact u4x4 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42) (neg2 b46)

theorem d18293 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 163 ∨ v 42 ∨ v 4 ∨ v 26 ∨ v 85 ∨ v 160 ∨ ¬ v 25 ∨ v 70 ∨ v 6 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d18294 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 5 ∨ ¬ v 78 ∨ v 26 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 22 ∨ v 75 ∨ v 160 ∨ ¬ v 25 ∨ v 70 ∨ v 6 ∨ v 73 ∨ ¬ v 2 ∨ v 118 ∨ v 76 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b163 : v 163 := u12x0 (d18243 v h) b42 b43 (neg2 b11) b127 b376 b348 b320 b85 b22 (neg2 b2) b18
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : ¬ v 120 := u12x0 (d18293 v h) (neg2 b163) b42 b4 b26 b85 b160 (neg2 b25) b70 b6 (neg2 b17) b18
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b71 : v 71 := u7x0 (d15923 v h) b72 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b161 : v 161 := u5x2 (d17168 v h) b5 (neg2 b163) b162 b160
  exact u3x3 h.g26.c3509 (neg2 b161) (neg2 b71) b6

theorem d18295 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 229 ∨ v 193 ∨ v 121 ∨ ¬ v 43 ∨ v 4 ∨ ¬ v 20 ∨ ¬ v 78 ∨ v 26 ∨ v 226 ∨ v 30 ∨ v 22 ∨ ¬ v 25 ∨ ¬ v 27 ∨ v 70 ∨ ¬ v 74 ∨ v 118 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : ¬ v 10 := u9x0 (d15929 v h) b22 b70 b72 b26 b18 (neg2 b3) (neg2 b25) (neg2 b17)
  have b71 : v 71 := u7x0 (d15923 v h) b72 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b21 : ¬ v 21 := u4x1 h.g5.c439 (neg2 b20) (neg2 b44) (neg2 b45)
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b23 : v 23 := u5x3 h.g12.c1424 b18 b21 (neg2 b74) b72
  have b31 : v 31 := u5x3 h.g14.c1677 b26 b29 b30 b72
  exact u4x4 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25) (neg2 b31)

end Cached8101.EightSquare
